import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国石油天然气管道保护法》第50、51、52、53、54、55、56、57条 · 法律责任触发、罚款幅度与处置分流

2010年6月25日通过、2010年10月1日起施行（版本键
2010-10-01），全法共61条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Economic.S043）。

本专题只核八条：第50条管道企业列举行为的限期改正、
逾期罚款与处分、同时违反其他法律转致、民事责任三款；
第51条损坏管道与盗窃、哄抢油气尚不构成犯罪的治安
管理处罚；第52条危害管道安全行为的停止、单位与个人
罚款、限期拆除与组织拆除；第53条未经批准施工作业的
停止、罚款与拆除；第54条列举行为的改正与情节严重
罚款；第55条民事责任；第56条政府与部门不履行职责的
上级机关责令改正与处分；第57条刑事责任。既有登记
第30、31、32、33、35、36、37、42、44、45条不重证；
他人在审专题涉及的第6、22、23、25、38、39条不在本
专题内；第58条管道附属设施定义、第59条施行前场所
搬迁清理、第60条海上管道特别规定授权与第61条施行
不在本专题内，施行条款不另写本地日期比较。

第50条第1款、第54条引文在仓库固定镜像中止于冒号，
列举行为不在镜像规范层中逐项展开，故以「有列举行为
之一」为单一外部事实入参、不编码列举穷尽、不编造
镜像外文字，逐条在范围说明中写明。罚款金额以人民币
分整数计，区间含本数；零不合规；负金额保留未定、
不落入否定分支、也不污染无关触发结论。

并列主体、并列行为、并列处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、也不
污染无关结论。多项结论依次对应各模型结论与范围
说明列明的顺序。
-/

namespace CnLaw.Semantics.Economic.PipelineProtection.PenaltyTriggers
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

/-- 5项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuint where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  fifthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值合取确证条件，供并列要件门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取确证条件，供并列主体与行为门控的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_model] def article50Para1 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 50, "1"⟩, "管道企业有下列行为之一的，由县级以上地方人民政府主管管道保护工作的部门责令限期改正；逾期不改正的，处二万元以上十万元以下的罚款；对直接负责的主管人员和其他直接责任人员给予处分："⟩
     methods := [.literal]
     conclusion := "管道企业有列举行为之一时，触发由县级以上地方人民政府主管管道保护工作的部门责令限期改正；逾期不改正时，另触发二万元以上十万元以下罚款与对直接负责的主管人员和其他直接责任人员给予处分。"
     scopeNote := "只核第50条第1款责令限期改正、逾期罚款、责任人员处分三项，依次为第一至第三项结论；仓库固定镜像本款引文止于冒号，列举行为不在镜像规范层中逐项展开，故以「有列举行为之一」为单一外部事实入参、不编码列举穷尽，罚款金额区间合规另由 article50Para1Fine 核对，处分与逾期不改正同门控的读法待法学复核。"
     externalFacts := ["管道企业是否有本条第1款列举行为之一", "是否逾期不改正"] },
   fun listedBehavior overdueNotCorrected => ⟨listedBehavior, (listedBehavior.and overdueNotCorrected), (listedBehavior.and overdueNotCorrected)⟩⟩

theorem article50Para1_established :
    (article50Para1.expected .established .established).firstTrigger = .established ∧
      (article50Para1.expected .established .established).secondTrigger = .established ∧
      (article50Para1.expected .established .established).thirdTrigger = .established := by
  decide

theorem article50Para1_gates :
    (article50Para1.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article50Para1.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article50Para1.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article50Para1.expected .negated .negated).firstTrigger = .negated ∧
      (article50Para1.expected .negated .negated).secondTrigger = .negated ∧
      (article50Para1.expected .negated .negated).thirdTrigger = .negated := by
  decide

theorem article50Para1_characterization (listedBehavior : FactStatus) (overdueNotCorrected : FactStatus) :
    ((article50Para1.expected listedBehavior overdueNotCorrected).firstTrigger = .established ↔
        listedBehavior = .established) ∧
      ((article50Para1.expected listedBehavior overdueNotCorrected).secondTrigger = .established ↔
        (listedBehavior = .established ∧ overdueNotCorrected = .established)) ∧
      ((article50Para1.expected listedBehavior overdueNotCorrected).thirdTrigger = .established ↔
        (listedBehavior = .established ∧ overdueNotCorrected = .established)) := by
  simp [article50Para1, factStatus_and_established_iff]

@[legal_model] def article50Para1Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 50, "1"⟩, "逾期不改正的，处二万元以上十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在二万元以上十万元以下时，幅度合规确立；恰达二万元或者十万元均在内。"
     scopeNote := "只核第50条第1款逾期罚款区间的金额合规；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents => if fineCents < 0 then .undetermined else if 2000000 ≤ fineCents ∧ fineCents ≤ 10000000 then .established else .negated⟩

theorem article50Para1Fine_established :
    article50Para1Fine.expected 2000000 = .established ∧
      article50Para1Fine.expected 10000000 = .established := by
  decide

theorem article50Para1Fine_gates :
    article50Para1Fine.expected (-1) = .undetermined ∧
      article50Para1Fine.expected 0 = .negated ∧
      article50Para1Fine.expected 1999999 = .negated ∧
      article50Para1Fine.expected 10000001 = .negated := by
  decide

theorem article50Para1Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    (article50Para1Fine.expected fineCents = .established ↔ 2000000 ≤ fineCents ∧ fineCents ≤ 10000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 2000000 ≤ fineCents ∧ fineCents ≤ 10000000 <;> simp [article50Para1Fine, h, h1]

@[legal_model] def article50Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 50, "2"⟩, "管道企业违反本法规定的行为同时违反建设工程质量管理、安全生产、消防等其他法律的，依照其他法律的规定处罚。"⟩
     methods := [.literal]
     conclusion := "管道企业违反本法规定的行为同时违反建设工程质量管理、安全生产、消防等其他法律时，触发依照其他法律的规定处罚；四类其他法律违反逐项独立入参，任一确立时其余未定不污染。"
     scopeNote := "只核第50条第2款依照其他法律的规定处罚一项转致触发；建设工程质量管理、安全生产、消防与「等」所涵盖的其他法律逐项独立入参，其他法律的具体处罚种类与幅度不在本结论内。"
     externalFacts := ["管道企业是否违反本法规定", "是否同时违反建设工程质量管理法律", "是否同时违反安全生产法律", "是否同时违反消防法律", "是否同时违反等其他法律"] },
   fun violatesThisLaw violatesConstructionQuality violatesWorkSafety violatesFireProtection violatesOtherLaw => (violatesThisLaw.and (((violatesConstructionQuality.or violatesWorkSafety).or violatesFireProtection).or violatesOtherLaw))⟩

theorem article50Para2_established :
    article50Para2.expected .established .established .established .established .established = .established := by
  decide

theorem article50Para2_gates :
    article50Para2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article50Para2.expected .negated .negated .negated .negated .negated = .negated := by
  decide

theorem article50Para2_characterization (violatesThisLaw : FactStatus) (violatesConstructionQuality : FactStatus) (violatesWorkSafety : FactStatus) (violatesFireProtection : FactStatus) (violatesOtherLaw : FactStatus) :
    (article50Para2.expected violatesThisLaw violatesConstructionQuality violatesWorkSafety violatesFireProtection violatesOtherLaw = .established ↔
        (violatesThisLaw = .established ∧ (((violatesConstructionQuality = .established ∨ violatesWorkSafety = .established) ∨ violatesFireProtection = .established) ∨ violatesOtherLaw = .established))) := by
  simp [article50Para2, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article50Para3 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 50, "3"⟩, "管道企业给他人合法权益造成损害的，依法承担民事责任。"⟩
     methods := [.literal]
     conclusion := "管道企业给他人合法权益造成损害时，触发依法承担民事责任。"
     scopeNote := "只核第50条第3款依法承担民事责任一项触发；主体限于管道企业，损害数额与赔偿方式条文未定、不在本结论内。"
     externalFacts := ["主体是否为管道企业", "是否给他人合法权益造成损害"] },
   fun isPipelineEnterprise causesDamageToOthers => (isPipelineEnterprise.and causesDamageToOthers)⟩

theorem article50Para3_established :
    article50Para3.expected .established .established = .established := by
  decide

theorem article50Para3_gates :
    article50Para3.expected .undetermined .undetermined = .undetermined ∧
      article50Para3.expected .negated .negated = .negated := by
  decide

theorem article50Para3_characterization (isPipelineEnterprise : FactStatus) (causesDamageToOthers : FactStatus) :
    (article50Para3.expected isPipelineEnterprise causesDamageToOthers = .established ↔
        (isPipelineEnterprise = .established ∧ causesDamageToOthers = .established)) := by
  simp [article50Para3, factStatus_and_established_iff]

@[legal_model] def article51 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 51, "1"⟩, "采用移动、切割、打孔、砸撬、拆卸等手段损坏管道或者盗窃、哄抢管道输送、泄漏、排放的石油、天然气，尚不构成犯罪的，依法给予治安管理处罚。"⟩
     methods := [.literal]
     conclusion := "采用移动、切割、打孔、砸撬、拆卸等手段损坏管道，或者盗窃、哄抢管道输送、泄漏、排放的石油、天然气，尚不构成犯罪时，触发依法给予治安管理处罚；六种手段、损坏与盗窃、哄抢逐项独立入参。"
     scopeNote := "只核第51条依法给予治安管理处罚一项触发；移动、切割、打孔、砸撬、拆卸与「等」所涵盖的其他手段逐项独立入参，盗窃、哄抢的对象限于管道输送、泄漏、排放的石油、天然气，尚不构成犯罪未定时保留未定，治安管理处罚的具体种类与幅度不在本结论内。"
     externalFacts := ["是否采用移动手段", "是否采用切割手段", "是否采用打孔手段", "是否采用砸撬手段", "是否采用拆卸手段", "是否采用等其他手段", "是否损坏管道", "是否盗窃管道输送、泄漏、排放的石油、天然气", "是否哄抢管道输送、泄漏、排放的石油、天然气", "是否尚不构成犯罪"] },
   fun movesPipeline cutsPipeline drillsPipeline smashesOrPriesPipeline dismantlesPipeline otherDamagingMeans damagesPipeline stealsOilOrGas lootsOilOrGas notConstitutingCrime => (((((((((movesPipeline.or cutsPipeline).or drillsPipeline).or smashesOrPriesPipeline).or dismantlesPipeline).or otherDamagingMeans).and damagesPipeline).or stealsOilOrGas).or lootsOilOrGas).and notConstitutingCrime)⟩

theorem article51_established :
    article51.expected .established .established .established .established .established .established .established .established .established .established = .established := by
  decide

theorem article51_gates :
    article51.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article51.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = .negated := by
  decide

theorem article51_characterization (movesPipeline : FactStatus) (cutsPipeline : FactStatus) (drillsPipeline : FactStatus) (smashesOrPriesPipeline : FactStatus) (dismantlesPipeline : FactStatus) (otherDamagingMeans : FactStatus) (damagesPipeline : FactStatus) (stealsOilOrGas : FactStatus) (lootsOilOrGas : FactStatus) (notConstitutingCrime : FactStatus) :
    (article51.expected movesPipeline cutsPipeline drillsPipeline smashesOrPriesPipeline dismantlesPipeline otherDamagingMeans damagesPipeline stealsOilOrGas lootsOilOrGas notConstitutingCrime = .established ↔
        (((((((((movesPipeline = .established ∨ cutsPipeline = .established) ∨ drillsPipeline = .established) ∨ smashesOrPriesPipeline = .established) ∨ dismantlesPipeline = .established) ∨ otherDamagingMeans = .established) ∧ damagesPipeline = .established) ∨ stealsOilOrGas = .established) ∨ lootsOilOrGas = .established) ∧ notConstitutingCrime = .established)) := by
  simp [article51, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article52 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuint) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 52, "1"⟩, "违反本法第二十九条、第三十条、第三十二条或者第三十三条第一款的规定，实施危害管道安全行为的，由县级以上地方人民政府主管管道保护工作的部门责令停止违法行为；情节较重的，对单位处一万元以上十万元以下的罚款，对个人处二百元以上二千元以下的罚款；对违法修建的建筑物、构筑物或者其他设施限期拆除；逾期未拆除的，由县级以上地方人民政府主管管道保护工作的部门组织拆除，所需费用由违法行为人承担。"⟩
     methods := [.literal]
     conclusion := "违反本法第二十九条、第三十条、第三十二条或者第三十三条第一款的规定，实施危害管道安全行为时，触发责令停止违法行为与对违法修建的建筑物、构筑物或者其他设施限期拆除；情节较重时，另触发对单位一万元以上十万元以下罚款与对个人二百元以上二千元以下罚款；逾期未拆除时，另触发组织拆除与所需费用由违法行为人承担。"
     scopeNote := "只核第52条责令停止违法行为、对单位罚款、对个人罚款、限期拆除、组织拆除与费用承担五项，依次为第一至第五项结论；违反第二十九条、第三十条、第三十二条、第三十三条第一款逐项独立入参，主体为单位与主体为个人逐项独立入参、情节较重未定时只影响罚款两项，罚款金额区间合规另由 article52Fine 核对，拆除费用数额不在本结论内。"
     externalFacts := ["是否违反本法第二十九条规定", "是否违反本法第三十条规定", "是否违反本法第三十二条规定", "是否违反本法第三十三条第一款规定", "是否实施危害管道安全行为", "是否情节较重", "主体是否为单位", "主体是否为个人", "是否逾期未拆除违法修建的建筑物、构筑物或者其他设施"] },
   fun violatesArticle29 violatesArticle30 violatesArticle32 violatesArticle33Para1 implementsHazardousAct relativelySerious isUnit isIndividual overdueNotDemolished => ⟨((((violatesArticle29.or violatesArticle30).or violatesArticle32).or violatesArticle33Para1).and implementsHazardousAct), ((((((violatesArticle29.or violatesArticle30).or violatesArticle32).or violatesArticle33Para1).and implementsHazardousAct).and relativelySerious).and isUnit), ((((((violatesArticle29.or violatesArticle30).or violatesArticle32).or violatesArticle33Para1).and implementsHazardousAct).and relativelySerious).and isIndividual), ((((violatesArticle29.or violatesArticle30).or violatesArticle32).or violatesArticle33Para1).and implementsHazardousAct), (((((violatesArticle29.or violatesArticle30).or violatesArticle32).or violatesArticle33Para1).and implementsHazardousAct).and overdueNotDemolished)⟩⟩

theorem article52_established :
    (article52.expected .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article52.expected .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article52.expected .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article52.expected .established .established .established .established .established .established .established .established .established).fourthTrigger = .established ∧
      (article52.expected .established .established .established .established .established .established .established .established .established).fifthTrigger = .established := by
  decide

theorem article52_gates :
    (article52.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article52.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article52.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article52.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article52.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).fifthTrigger = .undetermined ∧
      (article52.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article52.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article52.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article52.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).fourthTrigger = .negated ∧
      (article52.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).fifthTrigger = .negated := by
  decide

theorem article52_characterization (violatesArticle29 : FactStatus) (violatesArticle30 : FactStatus) (violatesArticle32 : FactStatus) (violatesArticle33Para1 : FactStatus) (implementsHazardousAct : FactStatus) (relativelySerious : FactStatus) (isUnit : FactStatus) (isIndividual : FactStatus) (overdueNotDemolished : FactStatus) :
    ((article52.expected violatesArticle29 violatesArticle30 violatesArticle32 violatesArticle33Para1 implementsHazardousAct relativelySerious isUnit isIndividual overdueNotDemolished).firstTrigger = .established ↔
        ((((violatesArticle29 = .established ∨ violatesArticle30 = .established) ∨ violatesArticle32 = .established) ∨ violatesArticle33Para1 = .established) ∧ implementsHazardousAct = .established)) ∧
      ((article52.expected violatesArticle29 violatesArticle30 violatesArticle32 violatesArticle33Para1 implementsHazardousAct relativelySerious isUnit isIndividual overdueNotDemolished).secondTrigger = .established ↔
        ((((((violatesArticle29 = .established ∨ violatesArticle30 = .established) ∨ violatesArticle32 = .established) ∨ violatesArticle33Para1 = .established) ∧ implementsHazardousAct = .established) ∧ relativelySerious = .established) ∧ isUnit = .established)) ∧
      ((article52.expected violatesArticle29 violatesArticle30 violatesArticle32 violatesArticle33Para1 implementsHazardousAct relativelySerious isUnit isIndividual overdueNotDemolished).thirdTrigger = .established ↔
        ((((((violatesArticle29 = .established ∨ violatesArticle30 = .established) ∨ violatesArticle32 = .established) ∨ violatesArticle33Para1 = .established) ∧ implementsHazardousAct = .established) ∧ relativelySerious = .established) ∧ isIndividual = .established)) ∧
      ((article52.expected violatesArticle29 violatesArticle30 violatesArticle32 violatesArticle33Para1 implementsHazardousAct relativelySerious isUnit isIndividual overdueNotDemolished).fourthTrigger = .established ↔
        ((((violatesArticle29 = .established ∨ violatesArticle30 = .established) ∨ violatesArticle32 = .established) ∨ violatesArticle33Para1 = .established) ∧ implementsHazardousAct = .established)) ∧
      ((article52.expected violatesArticle29 violatesArticle30 violatesArticle32 violatesArticle33Para1 implementsHazardousAct relativelySerious isUnit isIndividual overdueNotDemolished).fifthTrigger = .established ↔
        (((((violatesArticle29 = .established ∨ violatesArticle30 = .established) ∨ violatesArticle32 = .established) ∨ violatesArticle33Para1 = .established) ∧ implementsHazardousAct = .established) ∧ overdueNotDemolished = .established)) := by
  simp [article52, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article52Fine :
    LegalModel (Int → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 52, "1"⟩, "情节较重的，对单位处一万元以上十万元以下的罚款，对个人处二百元以上二千元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在一万元以上十万元以下时，对单位罚款幅度合规确立；拟定罚款在二百元以上二千元以下时，对个人罚款幅度合规确立；一万元恰为对单位档下限、二千元恰为对个人档上限。"
     scopeNote := "只核第52条对单位、对个人两档罚款区间的金额合规，依次为第一、第二项结论；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，主体类别与情节较重门控另由 article52 核对。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents => if fineCents < 0 then ⟨.undetermined, .undetermined⟩ else ⟨if 1000000 ≤ fineCents ∧ fineCents ≤ 10000000 then .established else .negated, if 20000 ≤ fineCents ∧ fineCents ≤ 200000 then .established else .negated⟩⟩

theorem article52Fine_established :
    (article52Fine.expected 1000000).firstTrigger = .established ∧
      (article52Fine.expected 10000000).firstTrigger = .established ∧
      (article52Fine.expected 20000).secondTrigger = .established ∧
      (article52Fine.expected 200000).secondTrigger = .established := by
  decide

theorem article52Fine_gates :
    (article52Fine.expected (-1)).firstTrigger = .undetermined ∧
      (article52Fine.expected 0).firstTrigger = .negated ∧
      (article52Fine.expected 999999).firstTrigger = .negated ∧
      (article52Fine.expected 10000001).firstTrigger = .negated ∧
      (article52Fine.expected (-1)).secondTrigger = .undetermined ∧
      (article52Fine.expected 0).secondTrigger = .negated ∧
      (article52Fine.expected 19999).secondTrigger = .negated ∧
      (article52Fine.expected 200001).secondTrigger = .negated := by
  decide

theorem article52Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    ((article52Fine.expected fineCents).firstTrigger = .established ↔ 1000000 ≤ fineCents ∧ fineCents ≤ 10000000) ∧
      ((article52Fine.expected fineCents).secondTrigger = .established ↔ 20000 ≤ fineCents ∧ fineCents ≤ 200000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 1000000 ≤ fineCents ∧ fineCents ≤ 10000000 <;> by_cases h2 : 20000 ≤ fineCents ∧ fineCents ≤ 200000 <;> simp [article52Fine, h, h1, h2]

@[legal_model] def article53 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 53, "1"⟩, "未经依法批准，进行本法第三十三条第二款或者第三十五条规定的施工作业的，由县级以上地方人民政府主管管道保护工作的部门责令停止违法行为；情节较重的，处一万元以上五万元以下的罚款；对违法修建的危害管道安全的建筑物、构筑物或者其他设施限期拆除；逾期未拆除的，由县级以上地方人民政府主管管道保护工作的部门组织拆除，所需费用由违法行为人承担。"⟩
     methods := [.literal]
     conclusion := "未经依法批准，进行本法第三十三条第二款或者第三十五条规定的施工作业时，触发责令停止违法行为与对违法修建的危害管道安全的建筑物、构筑物或者其他设施限期拆除；情节较重时，另触发一万元以上五万元以下罚款；逾期未拆除时，另触发组织拆除与所需费用由违法行为人承担。"
     scopeNote := "只核第53条责令停止违法行为、罚款、限期拆除、组织拆除与费用承担四项，依次为第一至第四项结论；第三十三条第二款与第三十五条规定的施工作业逐项独立入参，未经依法批准为共同门控，情节较重未定时只影响罚款一项，罚款金额区间合规另由 article53Fine 核对，拆除费用数额不在本结论内。"
     externalFacts := ["是否未经依法批准", "是否进行本法第三十三条第二款规定的施工作业", "是否进行本法第三十五条规定的施工作业", "是否情节较重", "是否逾期未拆除违法修建的危害管道安全的建筑物、构筑物或者其他设施"] },
   fun withoutApproval constructionArticle33Para2 constructionArticle35 relativelySerious overdueNotDemolished => ⟨(withoutApproval.and (constructionArticle33Para2.or constructionArticle35)), ((withoutApproval.and (constructionArticle33Para2.or constructionArticle35)).and relativelySerious), (withoutApproval.and (constructionArticle33Para2.or constructionArticle35)), ((withoutApproval.and (constructionArticle33Para2.or constructionArticle35)).and overdueNotDemolished)⟩⟩

theorem article53_established :
    (article53.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article53.expected .established .established .established .established .established).secondTrigger = .established ∧
      (article53.expected .established .established .established .established .established).thirdTrigger = .established ∧
      (article53.expected .established .established .established .established .established).fourthTrigger = .established := by
  decide

theorem article53_gates :
    (article53.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article53.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article53.expected .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article53.expected .undetermined .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article53.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article53.expected .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article53.expected .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article53.expected .negated .negated .negated .negated .negated).fourthTrigger = .negated := by
  decide

theorem article53_characterization (withoutApproval : FactStatus) (constructionArticle33Para2 : FactStatus) (constructionArticle35 : FactStatus) (relativelySerious : FactStatus) (overdueNotDemolished : FactStatus) :
    ((article53.expected withoutApproval constructionArticle33Para2 constructionArticle35 relativelySerious overdueNotDemolished).firstTrigger = .established ↔
        (withoutApproval = .established ∧ (constructionArticle33Para2 = .established ∨ constructionArticle35 = .established))) ∧
      ((article53.expected withoutApproval constructionArticle33Para2 constructionArticle35 relativelySerious overdueNotDemolished).secondTrigger = .established ↔
        ((withoutApproval = .established ∧ (constructionArticle33Para2 = .established ∨ constructionArticle35 = .established)) ∧ relativelySerious = .established)) ∧
      ((article53.expected withoutApproval constructionArticle33Para2 constructionArticle35 relativelySerious overdueNotDemolished).thirdTrigger = .established ↔
        (withoutApproval = .established ∧ (constructionArticle33Para2 = .established ∨ constructionArticle35 = .established))) ∧
      ((article53.expected withoutApproval constructionArticle33Para2 constructionArticle35 relativelySerious overdueNotDemolished).fourthTrigger = .established ↔
        ((withoutApproval = .established ∧ (constructionArticle33Para2 = .established ∨ constructionArticle35 = .established)) ∧ overdueNotDemolished = .established)) := by
  simp [article53, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article53Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 53, "1"⟩, "情节较重的，处一万元以上五万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在一万元以上五万元以下时，幅度合规确立；恰达一万元或者五万元均在内。"
     scopeNote := "只核第53条情节较重罚款区间的金额合规；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents => if fineCents < 0 then .undetermined else if 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 then .established else .negated⟩

theorem article53Fine_established :
    article53Fine.expected 1000000 = .established ∧
      article53Fine.expected 5000000 = .established := by
  decide

theorem article53Fine_gates :
    article53Fine.expected (-1) = .undetermined ∧
      article53Fine.expected 0 = .negated ∧
      article53Fine.expected 999999 = .negated ∧
      article53Fine.expected 5000001 = .negated := by
  decide

theorem article53Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    (article53Fine.expected fineCents = .established ↔ 1000000 ≤ fineCents ∧ fineCents ≤ 5000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 <;> simp [article53Fine, h, h1]

@[legal_model] def article54 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 54, "1"⟩, "违反本法规定，有下列行为之一的，由县级以上地方人民政府主管管道保护工作的部门责令改正；情节严重的，处二百元以上一千元以下的罚款："⟩
     methods := [.literal]
     conclusion := "违反本法规定，有列举行为之一时，触发由县级以上地方人民政府主管管道保护工作的部门责令改正；情节严重时，另触发二百元以上一千元以下罚款。"
     scopeNote := "只核第54条责令改正、情节严重罚款两项，依次为第一、第二项结论；仓库固定镜像本条引文止于冒号，列举行为不在镜像规范层中逐项展开，故以「有列举行为之一」为单一外部事实入参、不编码列举穷尽，罚款金额区间合规另由 article54Fine 核对。"
     externalFacts := ["是否违反本法规定", "是否有本条列举行为之一", "是否情节严重"] },
   fun violatesThisLaw listedBehavior seriousCircumstances => ⟨(violatesThisLaw.and listedBehavior), ((violatesThisLaw.and listedBehavior).and seriousCircumstances)⟩⟩

theorem article54_established :
    (article54.expected .established .established .established).firstTrigger = .established ∧
      (article54.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article54_gates :
    (article54.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article54.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article54.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article54.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article54_characterization (violatesThisLaw : FactStatus) (listedBehavior : FactStatus) (seriousCircumstances : FactStatus) :
    ((article54.expected violatesThisLaw listedBehavior seriousCircumstances).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ listedBehavior = .established)) ∧
      ((article54.expected violatesThisLaw listedBehavior seriousCircumstances).secondTrigger = .established ↔
        ((violatesThisLaw = .established ∧ listedBehavior = .established) ∧ seriousCircumstances = .established)) := by
  simp [article54, factStatus_and_established_iff]

@[legal_model] def article54Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 54, "1"⟩, "情节严重的，处二百元以上一千元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在二百元以上一千元以下时，幅度合规确立；恰达二百元或者一千元均在内。"
     scopeNote := "只核第54条情节严重罚款区间的金额合规；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents => if fineCents < 0 then .undetermined else if 20000 ≤ fineCents ∧ fineCents ≤ 100000 then .established else .negated⟩

theorem article54Fine_established :
    article54Fine.expected 20000 = .established ∧
      article54Fine.expected 100000 = .established := by
  decide

theorem article54Fine_gates :
    article54Fine.expected (-1) = .undetermined ∧
      article54Fine.expected 0 = .negated ∧
      article54Fine.expected 19999 = .negated ∧
      article54Fine.expected 100001 = .negated := by
  decide

theorem article54Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    (article54Fine.expected fineCents = .established ↔ 20000 ≤ fineCents ∧ fineCents ≤ 100000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 20000 ≤ fineCents ∧ fineCents ≤ 100000 <;> simp [article54Fine, h, h1]

@[legal_model] def article55 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 55, "1"⟩, "违反本法规定，实施危害管道安全的行为，给管道企业造成损害的，依法承担民事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定，实施危害管道安全的行为，给管道企业造成损害时，触发依法承担民事责任。"
     scopeNote := "只核第55条依法承担民事责任一项触发；违反本法规定、实施危害管道安全的行为、给管道企业造成损害三项逐项独立入参，损害数额与赔偿方式条文未定、不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否实施危害管道安全的行为", "是否给管道企业造成损害"] },
   fun violatesThisLaw implementsHazardousAct causesDamageToPipelineEnterprise => ((violatesThisLaw.and implementsHazardousAct).and causesDamageToPipelineEnterprise)⟩

theorem article55_established :
    article55.expected .established .established .established = .established := by
  decide

theorem article55_gates :
    article55.expected .undetermined .undetermined .undetermined = .undetermined ∧
      article55.expected .negated .negated .negated = .negated := by
  decide

theorem article55_characterization (violatesThisLaw : FactStatus) (implementsHazardousAct : FactStatus) (causesDamageToPipelineEnterprise : FactStatus) :
    (article55.expected violatesThisLaw implementsHazardousAct causesDamageToPipelineEnterprise = .established ↔
        ((violatesThisLaw = .established ∧ implementsHazardousAct = .established) ∧ causesDamageToPipelineEnterprise = .established)) := by
  simp [article55, factStatus_and_established_iff]

@[legal_model] def article56 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 56, "1"⟩, "县级以上地方人民政府及其主管管道保护工作的部门或者其他有关部门，违反本法规定，对应当组织排除的管道外部安全隐患不及时组织排除，发现危害管道安全的行为或者接到对危害管道安全行为的举报后不依法予以查处，或者有其他不依照本法规定履行职责的行为的，由其上级机关责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府及其主管管道保护工作的部门或者其他有关部门，违反本法规定，对应当组织排除的管道外部安全隐患不及时组织排除，发现危害管道安全的行为或者接到举报后不依法予以查处，或者有其他不依照本法规定履行职责的行为时，触发由其上级机关责令改正与对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第56条上级机关责令改正、责任人员处分两项，依次为第一、第二项结论；县级以上地方人民政府、主管管道保护工作的部门、其他有关部门三类主体逐项独立入参，不及时组织排除、发现后不依法查处、接到举报后不依法查处、其他不履行职责四种情形逐项独立入参，处分档次不在本结论内。"
     externalFacts := ["主体是否为县级以上地方人民政府", "主体是否为主管管道保护工作的部门", "主体是否为其他有关部门", "是否违反本法规定", "是否对应当组织排除的管道外部安全隐患不及时组织排除", "是否发现危害管道安全的行为后不依法予以查处", "是否接到对危害管道安全行为的举报后不依法予以查处", "是否有其他不依照本法规定履行职责的行为"] },
   fun isCountyAboveGovernment isPipelineProtectionDepartment isOtherDepartment violatesThisLaw failsToOrganizeElimination failsToInvestigateAfterDiscovery failsToInvestigateAfterReport otherNonPerformance => ⟨((((isCountyAboveGovernment.or isPipelineProtectionDepartment).or isOtherDepartment).and violatesThisLaw).and (((failsToOrganizeElimination.or failsToInvestigateAfterDiscovery).or failsToInvestigateAfterReport).or otherNonPerformance)), ((((isCountyAboveGovernment.or isPipelineProtectionDepartment).or isOtherDepartment).and violatesThisLaw).and (((failsToOrganizeElimination.or failsToInvestigateAfterDiscovery).or failsToInvestigateAfterReport).or otherNonPerformance))⟩⟩

theorem article56_established :
    (article56.expected .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article56.expected .established .established .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article56_gates :
    (article56.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article56.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article56.expected .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article56.expected .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article56_characterization (isCountyAboveGovernment : FactStatus) (isPipelineProtectionDepartment : FactStatus) (isOtherDepartment : FactStatus) (violatesThisLaw : FactStatus) (failsToOrganizeElimination : FactStatus) (failsToInvestigateAfterDiscovery : FactStatus) (failsToInvestigateAfterReport : FactStatus) (otherNonPerformance : FactStatus) :
    ((article56.expected isCountyAboveGovernment isPipelineProtectionDepartment isOtherDepartment violatesThisLaw failsToOrganizeElimination failsToInvestigateAfterDiscovery failsToInvestigateAfterReport otherNonPerformance).firstTrigger = .established ↔
        ((((isCountyAboveGovernment = .established ∨ isPipelineProtectionDepartment = .established) ∨ isOtherDepartment = .established) ∧ violatesThisLaw = .established) ∧ (((failsToOrganizeElimination = .established ∨ failsToInvestigateAfterDiscovery = .established) ∨ failsToInvestigateAfterReport = .established) ∨ otherNonPerformance = .established))) ∧
      ((article56.expected isCountyAboveGovernment isPipelineProtectionDepartment isOtherDepartment violatesThisLaw failsToOrganizeElimination failsToInvestigateAfterDiscovery failsToInvestigateAfterReport otherNonPerformance).secondTrigger = .established ↔
        ((((isCountyAboveGovernment = .established ∨ isPipelineProtectionDepartment = .established) ∨ isOtherDepartment = .established) ∧ violatesThisLaw = .established) ∧ (((failsToOrganizeElimination = .established ∨ failsToInvestigateAfterDiscovery = .established) ∨ failsToInvestigateAfterReport = .established) ∨ otherNonPerformance = .established))) := by
  simp [article56, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article57 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_043", "2010-10-01", 57, "1"⟩, "违反本法规定，构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定，构成犯罪时，触发依法追究刑事责任。"
     scopeNote := "只核第57条依法追究刑事责任一项触发；构成犯罪未定时保留未定，罪名与刑罚不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否构成犯罪"] },
   fun violatesThisLaw constitutesCrime => (violatesThisLaw.and constitutesCrime)⟩

theorem article57_established :
    article57.expected .established .established = .established := by
  decide

theorem article57_gates :
    article57.expected .undetermined .undetermined = .undetermined ∧
      article57.expected .negated .negated = .negated := by
  decide

theorem article57_characterization (violatesThisLaw : FactStatus) (constitutesCrime : FactStatus) :
    (article57.expected violatesThisLaw constitutesCrime = .established ↔
        (violatesThisLaw = .established ∧ constitutesCrime = .established)) := by
  simp [article57, factStatus_and_established_iff]

end CnLaw.Semantics.Economic.PipelineProtection.PenaltyTriggers
