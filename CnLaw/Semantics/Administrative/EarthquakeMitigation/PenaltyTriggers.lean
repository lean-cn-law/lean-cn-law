import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国防震减灾法》第82、83、84、86、88、89、90、91条 · 法律责任触发、罚款幅度与处置分流

2008年12月27日修订、2009年5月1日施行本（版本键
2009-05-01），全法共93条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Administrative.S033）。

本专题只核八条：第82条三类未履行职责行为的处分触发；
第83条未按标准进行地震监测台网建设的改正、补救与
处分；第84条所列行为的停止、恢复与赔偿，单位与个人
情节严重的罚款触发及幅度，构成违反治安管理行为的
公安处罚；第86条外国的组织或者个人未经批准从事地震
监测活动的停止、没收与两档罚款幅度，外国人的停留、
居留与出境处置；第88条散布地震预测、预报意见及其
评审结果或者扰乱社会秩序构成违反治安管理行为的公安
处罚；第89条迟报、谎报、瞒报的改正与处分；第90条
侵占、截留、挪用资金、物资的追回、没收违法所得、
警告或者通报批评与处分；第91条构成犯罪的刑事责任。
既有登记第85、87条不重证；第84条第1款列举各项在
仓库固定镜像引文中缺失（引文止于冒号），本专题只以
「有该款所列行为之一」为入参、不逐项建模列举内容；
第92条定义、第93条施行不在本专题内，施行条款不另写
本地日期比较。

并列主体、并列行为、并列处置逐项独立入参；附加事实
未定时只影响依赖该事实的结论，未定不塌陷为否定、也不
污染无关结论，强三值析取中任一分支确立时结论即确立。
金额一律以人民币分整数计，负数保留未定、不落入否定
分支；第86条情节未定时恰为十万元在两档均合规、其余
两档并集内金额保留未定。多项结论依次对应各模型结论
与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.EarthquakeMitigation.PenaltyTriggers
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

@[legal_auxiliary "三值析取确证条件，供并列主体与并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article82 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 82, "1"⟩, "不依法作出行政许可或者办理批准文件的，发现违法行为或者接到对违法行为的举报后不予查处的，或者有其他未依照本法规定履行职责的行为的，对直接负责的主管人员和其他直接责任人员，依法给予处分。"⟩
     methods := [.literal]
     conclusion := "不依法作出行政许可或者办理批准文件、发现违法行为或者接到举报后不予查处、其他未依照本法规定履行职责，三类行为任一成立即触发对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第82条依法给予处分的触发；三类行为逐项独立入参，任一确立时处分触发即确立，未定只在可能影响结果时保留未定；处分种类与幅度不在本结论内。"
     externalFacts := ["是否不依法作出行政许可或者办理批准文件", "是否发现违法行为或者接到对违法行为的举报后不予查处", "是否有其他未依照本法规定履行职责的行为"] },
   fun unlawfulLicensing failureToInvestigate otherFailureToPerform => ((unlawfulLicensing.or failureToInvestigate).or otherFailureToPerform)⟩

theorem article82_established :
    article82.expected .established .negated .negated = .established ∧
      article82.expected .negated .established .negated = .established ∧
      article82.expected .negated .negated .established = .established := by
  decide

theorem article82_gates :
    article82.expected .undetermined .negated .negated = .undetermined ∧
      article82.expected .negated .negated .negated = .negated ∧
      article82.expected .established .undetermined .undetermined = .established := by
  decide

theorem article82_characterization (unlawfulLicensing failureToInvestigate otherFailureToPerform : FactStatus) :
    article82.expected unlawfulLicensing failureToInvestigate otherFailureToPerform = .established ↔
      (unlawfulLicensing = .established ∨ failureToInvestigate = .established ∨
        otherFailureToPerform = .established) := by
  simp [article82, factStatus_or_established_iff, or_assoc]

@[legal_model] def article83 :
    LegalModel (FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 83, "1"⟩, "未按照法律、法规和国家有关标准进行地震监测台网建设的，由国务院地震工作主管部门或者县级以上地方人民政府负责管理地震工作的部门或者机构责令改正，采取相应的补救措施；对直接负责的主管人员和其他直接责任人员，依法给予处分。"⟩
     methods := [.literal]
     conclusion := "未按照法律、法规和国家有关标准进行地震监测台网建设时，触发责令改正，触发采取相应的补救措施，并触发对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第83条责令改正（第一项结论）、采取相应的补救措施（第二项结论）与依法给予处分（第三项结论）；是否未按法律、法规和国家有关标准进行地震监测台网建设为单一入参，补救措施的具体内容与处分种类不在本结论内。"
     externalFacts := ["是否未按照法律、法规和国家有关标准进行地震监测台网建设"] },
   fun nonconformingNetworkConstruction => ⟨nonconformingNetworkConstruction, nonconformingNetworkConstruction, nonconformingNetworkConstruction⟩⟩

theorem article83_established :
    (article83.expected .established).firstTrigger = .established ∧
      (article83.expected .established).secondTrigger = .established ∧
      (article83.expected .established).thirdTrigger = .established := by
  decide

theorem article83_gates :
    (article83.expected .undetermined).firstTrigger = .undetermined ∧
      (article83.expected .undetermined).secondTrigger = .undetermined ∧
      (article83.expected .undetermined).thirdTrigger = .undetermined ∧
      (article83.expected .negated).firstTrigger = .negated ∧
      (article83.expected .negated).secondTrigger = .negated ∧
      (article83.expected .negated).thirdTrigger = .negated := by
  decide

theorem article83_characterization (nonconformingNetworkConstruction : FactStatus) :
    ((article83.expected nonconformingNetworkConstruction).firstTrigger = .established ↔
        nonconformingNetworkConstruction = .established) ∧
      ((article83.expected nonconformingNetworkConstruction).secondTrigger = .established ↔
        nonconformingNetworkConstruction = .established) ∧
      ((article83.expected nonconformingNetworkConstruction).thirdTrigger = .established ↔
        nonconformingNetworkConstruction = .established) := by
  simp [article83]

@[legal_model] def article84 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 84, "1"⟩, "违反本法规定，有下列行为之一的，由国务院地震工作主管部门或者县级以上地方人民政府负责管理地震工作的部门或者机构责令停止违法行为，恢复原状或者采取其他补救措施；造成损失的，依法承担赔偿责任："⟩
     methods := [.literal]
     conclusion := "有第84条第1款所列行为之一时，触发责令停止违法行为并恢复原状或者采取其他补救措施；该行为造成损失时，另触发依法承担赔偿责任。"
     scopeNote := "只核第84条第1款责令停止违法行为、恢复原状或者采取其他补救措施（第一项结论）与造成损失时依法承担赔偿责任（第二项结论）；是否有该款所列行为之一与是否造成损失逐项独立入参，仓库固定镜像该款引文止于冒号、未含列举各项，故列举内容不在本专题内、不逐项建模，赔偿数额不在本结论内。"
     externalFacts := ["是否有第84条第1款所列行为之一", "该行为是否造成损失"] },
   fun listedAct lossCaused => ⟨listedAct, (listedAct.and lossCaused)⟩⟩

theorem article84_established :
    (article84.expected .established .established).firstTrigger = .established ∧
      (article84.expected .established .established).secondTrigger = .established := by
  decide

theorem article84_gates :
    (article84.expected .established .undetermined).firstTrigger = .established ∧
      (article84.expected .established .undetermined).secondTrigger = .undetermined ∧
      (article84.expected .undetermined .established).firstTrigger = .undetermined ∧
      (article84.expected .undetermined .established).secondTrigger = .undetermined ∧
      (article84.expected .negated .established).firstTrigger = .negated ∧
      (article84.expected .negated .established).secondTrigger = .negated := by
  decide

theorem article84_characterization (listedAct lossCaused : FactStatus) :
    ((article84.expected listedAct lossCaused).firstTrigger = .established ↔
        listedAct = .established) ∧
      ((article84.expected listedAct lossCaused).secondTrigger = .established ↔
        (listedAct = .established ∧ lossCaused = .established)) := by
  simp [article84, factStatus_and_established_iff]

@[legal_model] def article84UnitFineTrigger :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 84, "2"⟩, "单位有前款所列违法行为，情节严重的，处二万元以上二十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "单位有第84条第1款所列违法行为且情节严重时，触发二万元以上二十万元以下罚款。"
     scopeNote := "只核第84条第2款单位罚款的触发；主体是否为单位、是否有前款所列违法行为、情节是否严重逐项独立入参，罚款幅度另由 article84UnitFineBand 核对，列举各项内容不在本专题内。"
     externalFacts := ["主体是否为单位", "是否有第84条第1款所列违法行为", "情节是否严重"] },
   fun isUnit listedAct seriousCircumstances => ((isUnit.and listedAct).and seriousCircumstances)⟩

theorem article84UnitFineTrigger_established :
    article84UnitFineTrigger.expected .established .established .established = .established := by
  decide

theorem article84UnitFineTrigger_gates :
    article84UnitFineTrigger.expected .established .established .undetermined = .undetermined ∧
      article84UnitFineTrigger.expected .established .established .negated = .negated ∧
      article84UnitFineTrigger.expected .negated .established .established = .negated := by
  decide

theorem article84UnitFineTrigger_characterization (isUnit listedAct seriousCircumstances : FactStatus) :
    article84UnitFineTrigger.expected isUnit listedAct seriousCircumstances = .established ↔
      (isUnit = .established ∧ listedAct = .established ∧ seriousCircumstances = .established) := by
  simp [article84UnitFineTrigger, factStatus_and_established_iff, and_assoc]

@[legal_model] def article84UnitFineBand :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 84, "2"⟩, "处二万元以上二十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在二万元以上二十万元以下时幅度合规确立；恰为二万元与恰为二十万元均在内。"
     scopeNote := "只核第84条第2款单位罚款二万元以上二十万元以下的幅度；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，是否触发罚款不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then .undetermined
     else if 2000000 ≤ fineCents ∧ fineCents ≤ 20000000
         then .established else .negated⟩

theorem article84UnitFineBand_established :
    article84UnitFineBand.expected 2000000 = .established ∧
      article84UnitFineBand.expected 20000000 = .established := by
  decide

theorem article84UnitFineBand_gates :
    article84UnitFineBand.expected 1999999 = .negated ∧
      article84UnitFineBand.expected 20000001 = .negated ∧
      article84UnitFineBand.expected (-1) = .undetermined := by
  decide

theorem article84UnitFineBand_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    article84UnitFineBand.expected fineCents = .established ↔
      2000000 ≤ fineCents ∧ fineCents ≤ 20000000 := by
  have h : ¬ fineCents < 0 := by omega
  by_cases hc : 2000000 ≤ fineCents ∧ fineCents ≤ 20000000 <;>
    simp [article84UnitFineBand, h, hc]

@[legal_model] def article84IndividualFineTrigger :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 84, "2"⟩, "个人有前款所列违法行为，情节严重的，处二千元以下的罚款"⟩
     methods := [.literal]
     conclusion := "个人有第84条第1款所列违法行为且情节严重时，触发二千元以下罚款。"
     scopeNote := "只核第84条第2款个人罚款的触发；主体是否为个人、是否有前款所列违法行为、情节是否严重逐项独立入参，罚款幅度另由 article84IndividualFineBand 核对，列举各项内容不在本专题内。"
     externalFacts := ["主体是否为个人", "是否有第84条第1款所列违法行为", "情节是否严重"] },
   fun isIndividual listedAct seriousCircumstances => ((isIndividual.and listedAct).and seriousCircumstances)⟩

theorem article84IndividualFineTrigger_established :
    article84IndividualFineTrigger.expected .established .established .established = .established := by
  decide

theorem article84IndividualFineTrigger_gates :
    article84IndividualFineTrigger.expected .established .established .undetermined = .undetermined ∧
      article84IndividualFineTrigger.expected .established .established .negated = .negated ∧
      article84IndividualFineTrigger.expected .negated .established .established = .negated := by
  decide

theorem article84IndividualFineTrigger_characterization (isIndividual listedAct seriousCircumstances : FactStatus) :
    article84IndividualFineTrigger.expected isIndividual listedAct seriousCircumstances = .established ↔
      (isIndividual = .established ∧ listedAct = .established ∧ seriousCircumstances = .established) := by
  simp [article84IndividualFineTrigger, factStatus_and_established_iff, and_assoc]

@[legal_model] def article84IndividualFineBand :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 84, "2"⟩, "处二千元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款为正数且不超过二千元时幅度合规确立；恰为二千元在内。"
     scopeNote := "只核第84条第2款个人罚款二千元以下的上限；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，拟定罚款为零时不编码为合规罚款，是否触发罚款不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then .undetermined
     else if 1 ≤ fineCents ∧ fineCents ≤ 200000
         then .established else .negated⟩

theorem article84IndividualFineBand_established :
    article84IndividualFineBand.expected 1 = .established ∧
      article84IndividualFineBand.expected 200000 = .established := by
  decide

theorem article84IndividualFineBand_gates :
    article84IndividualFineBand.expected 0 = .negated ∧
      article84IndividualFineBand.expected 200001 = .negated ∧
      article84IndividualFineBand.expected (-1) = .undetermined := by
  decide

theorem article84IndividualFineBand_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    article84IndividualFineBand.expected fineCents = .established ↔
      1 ≤ fineCents ∧ fineCents ≤ 200000 := by
  have h : ¬ fineCents < 0 := by omega
  by_cases hc : 1 ≤ fineCents ∧ fineCents ≤ 200000 <;>
    simp [article84IndividualFineBand, h, hc]

@[legal_model] def article84PublicSecurity :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 84, "2"⟩, "构成违反治安管理行为的，由公安机关依法给予处罚。"⟩
     methods := [.literal]
     conclusion := "第84条情形构成违反治安管理行为时，触发由公安机关依法给予处罚。"
     scopeNote := "只核第84条第2款末句公安机关依法给予处罚的触发；是否构成违反治安管理行为为单一入参，处罚种类与幅度依治安管理处罚相关规定、不在本结论内。"
     externalFacts := ["第84条情形是否构成违反治安管理行为"] },
   fun constitutesPublicSecurityViolation => constitutesPublicSecurityViolation⟩

theorem article84PublicSecurity_established :
    article84PublicSecurity.expected .established = .established := by
  decide

theorem article84PublicSecurity_gates :
    article84PublicSecurity.expected .undetermined = .undetermined ∧
      article84PublicSecurity.expected .negated = .negated := by
  decide

theorem article84PublicSecurity_characterization (constitutesPublicSecurityViolation : FactStatus) :
    article84PublicSecurity.expected constitutesPublicSecurityViolation = .established ↔
      constitutesPublicSecurityViolation = .established := by
  simp [article84PublicSecurity]

@[legal_model] def article86 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 86, "1"⟩, "违反本法规定，外国的组织或者个人未经批准，在中华人民共和国领域和中华人民共和国管辖的其他海域从事地震监测活动的，由国务院地震工作主管部门责令停止违法行为，没收监测成果和监测设施，并处一万元以上十万元以下的罚款；情节严重的，并处十万元以上五十万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "外国的组织或者个人未经批准在中华人民共和国领域和中华人民共和国管辖的其他海域从事地震监测活动时，触发责令停止违法行为，触发没收监测成果和监测设施，并触发并处罚款。"
     scopeNote := "只核第86条第1款责令停止违法行为（第一项结论）、没收监测成果和监测设施（第二项结论）与并处罚款（第三项结论）；主体是否为外国的组织或者个人、是否未经批准、是否在中华人民共和国领域和中华人民共和国管辖的其他海域从事地震监测活动逐项独立入参，罚款幅度另由 article86FineBand 核对。"
     externalFacts := ["主体是否为外国的组织或者个人", "是否未经批准", "是否在中华人民共和国领域和中华人民共和国管辖的其他海域从事地震监测活动"] },
   fun isForeignOrganizationOrIndividual withoutApproval monitoringInTerritoryOrWaters => ⟨((isForeignOrganizationOrIndividual.and withoutApproval).and monitoringInTerritoryOrWaters), ((isForeignOrganizationOrIndividual.and withoutApproval).and monitoringInTerritoryOrWaters), ((isForeignOrganizationOrIndividual.and withoutApproval).and monitoringInTerritoryOrWaters)⟩⟩

theorem article86_established :
    (article86.expected .established .established .established).firstTrigger = .established ∧
      (article86.expected .established .established .established).secondTrigger = .established ∧
      (article86.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article86_gates :
    (article86.expected .established .established .undetermined).firstTrigger = .undetermined ∧
      (article86.expected .established .established .undetermined).secondTrigger = .undetermined ∧
      (article86.expected .established .established .undetermined).thirdTrigger = .undetermined ∧
      (article86.expected .negated .established .established).firstTrigger = .negated ∧
      (article86.expected .negated .established .established).secondTrigger = .negated ∧
      (article86.expected .negated .established .established).thirdTrigger = .negated := by
  decide

theorem article86_characterization (isForeignOrganizationOrIndividual withoutApproval monitoringInTerritoryOrWaters : FactStatus) :
    ((article86.expected isForeignOrganizationOrIndividual withoutApproval monitoringInTerritoryOrWaters).firstTrigger = .established ↔
        (isForeignOrganizationOrIndividual = .established ∧ withoutApproval = .established ∧
          monitoringInTerritoryOrWaters = .established)) ∧
      ((article86.expected isForeignOrganizationOrIndividual withoutApproval monitoringInTerritoryOrWaters).secondTrigger = .established ↔
        (isForeignOrganizationOrIndividual = .established ∧ withoutApproval = .established ∧
          monitoringInTerritoryOrWaters = .established)) ∧
      ((article86.expected isForeignOrganizationOrIndividual withoutApproval monitoringInTerritoryOrWaters).thirdTrigger = .established ↔
        (isForeignOrganizationOrIndividual = .established ∧ withoutApproval = .established ∧
          monitoringInTerritoryOrWaters = .established)) := by
  simp [article86, factStatus_and_established_iff, and_assoc]

@[legal_model] def article86FineBand :
    LegalModel (FactStatus → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 86, "1"⟩, "并处一万元以上十万元以下的罚款；情节严重的，并处十万元以上五十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "情节不严重时拟定罚款在一万元以上十万元以下合规，情节严重时拟定罚款在十万元以上五十万元以下合规；恰为十万元在两档均合规，情节未定时恰为十万元仍合规、其余两档并集内金额保留未定。"
     scopeNote := "只核第86条第1款两档罚款幅度；情节是否严重与拟定罚款逐项独立入参，金额以人民币分整数计，负数保留未定、不落入否定分支，情节未定时不把任一档冒充确定幅度，是否触发罚款不在本结论内。"
     externalFacts := ["情节是否严重", "拟定罚款金额（人民币分）"] },
   fun seriousCircumstances fineCents =>
     if fineCents < 0 then .undetermined
     else match seriousCircumstances with
       | .established =>
           if 10000000 ≤ fineCents ∧ fineCents ≤ 50000000
             then .established else .negated
       | .negated =>
           if 1000000 ≤ fineCents ∧ fineCents ≤ 10000000
             then .established else .negated
       | .undetermined =>
           if fineCents = 10000000 then .established
           else if 1000000 ≤ fineCents ∧ fineCents ≤ 50000000
             then .undetermined else .negated⟩

theorem article86FineBand_established :
    article86FineBand.expected .negated 1000000 = .established ∧
      article86FineBand.expected .negated 10000000 = .established ∧
      article86FineBand.expected .established 10000000 = .established ∧
      article86FineBand.expected .established 50000000 = .established ∧
      article86FineBand.expected .undetermined 10000000 = .established := by
  decide

theorem article86FineBand_gates :
    article86FineBand.expected .negated 999999 = .negated ∧
      article86FineBand.expected .negated 10000001 = .negated ∧
      article86FineBand.expected .established 9999999 = .negated ∧
      article86FineBand.expected .established 50000001 = .negated ∧
      article86FineBand.expected .undetermined 5000000 = .undetermined ∧
      article86FineBand.expected .undetermined 60000000 = .negated ∧
      article86FineBand.expected .established (-1) = .undetermined := by
  decide

theorem article86FineBand_characterization (seriousCircumstances : FactStatus) (fineCents : Int) (hfine : 0 ≤ fineCents) :
    (seriousCircumstances = .established →
        (article86FineBand.expected seriousCircumstances fineCents = .established ↔
          10000000 ≤ fineCents ∧ fineCents ≤ 50000000)) ∧
      (seriousCircumstances = .negated →
        (article86FineBand.expected seriousCircumstances fineCents = .established ↔
          1000000 ≤ fineCents ∧ fineCents ≤ 10000000)) := by
  have h : ¬ fineCents < 0 := by omega
  constructor <;> intro hs <;> subst hs <;>
    by_cases hc : (10000000 ≤ fineCents ∧ fineCents ≤ 50000000) ∨
        (1000000 ≤ fineCents ∧ fineCents ≤ 10000000) <;>
    simp [article86FineBand, h] <;> omega

@[legal_model] def article86ForeignIndividual :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 86, "2"⟩, "外国人有前款规定行为的，除依照前款规定处罚外，还应当依照外国人入境出境管理法律的规定缩短其在中华人民共和国停留的期限或者取消其在中华人民共和国居留的资格；情节严重的，限期出境或者驱逐出境。"⟩
     methods := [.literal]
     conclusion := "外国人有第86条第1款规定行为时，触发缩短其在中华人民共和国停留的期限或者取消其在中华人民共和国居留的资格；情节严重时，另触发限期出境或者驱逐出境。"
     scopeNote := "只核第86条第2款缩短停留期限或者取消居留资格（第一项结论）与情节严重时限期出境或者驱逐出境（第二项结论）；主体是否为外国人、是否有前款规定行为、情节是否严重逐项独立入参，情节未定时第一项仍可确立、第二项保留未定，两项各自的内部选择属裁量、不在本结论内。"
     externalFacts := ["主体是否为外国人", "是否有第86条第1款规定行为", "情节是否严重"] },
   fun isForeigner priorParagraphAct seriousCircumstances => ⟨(isForeigner.and priorParagraphAct), ((isForeigner.and priorParagraphAct).and seriousCircumstances)⟩⟩

theorem article86ForeignIndividual_established :
    (article86ForeignIndividual.expected .established .established .established).firstTrigger = .established ∧
      (article86ForeignIndividual.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article86ForeignIndividual_gates :
    (article86ForeignIndividual.expected .established .established .undetermined).firstTrigger = .established ∧
      (article86ForeignIndividual.expected .established .established .undetermined).secondTrigger = .undetermined ∧
      (article86ForeignIndividual.expected .established .established .negated).firstTrigger = .established ∧
      (article86ForeignIndividual.expected .established .established .negated).secondTrigger = .negated ∧
      (article86ForeignIndividual.expected .negated .established .established).firstTrigger = .negated ∧
      (article86ForeignIndividual.expected .negated .established .established).secondTrigger = .negated := by
  decide

theorem article86ForeignIndividual_characterization (isForeigner priorParagraphAct seriousCircumstances : FactStatus) :
    ((article86ForeignIndividual.expected isForeigner priorParagraphAct seriousCircumstances).firstTrigger = .established ↔
        (isForeigner = .established ∧ priorParagraphAct = .established)) ∧
      ((article86ForeignIndividual.expected isForeigner priorParagraphAct seriousCircumstances).secondTrigger = .established ↔
        (isForeigner = .established ∧ priorParagraphAct = .established ∧
          seriousCircumstances = .established)) := by
  simp [article86ForeignIndividual, factStatus_and_established_iff, and_assoc]

@[legal_model] def article88 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 88, "1"⟩, "违反本法规定，向社会散布地震预测意见、地震预报意见及其评审结果，或者在地震灾后过渡性安置、地震灾后恢复重建中扰乱社会秩序，构成违反治安管理行为的，由公安机关依法给予处罚。"⟩
     methods := [.literal]
     conclusion := "向社会散布地震预测意见、地震预报意见或者其评审结果，或者在地震灾后过渡性安置、地震灾后恢复重建中扰乱社会秩序，且构成违反治安管理行为时，触发由公安机关依法给予处罚。"
     scopeNote := "只核第88条公安机关依法给予处罚的触发；散布地震预测意见、散布地震预报意见、散布其评审结果、扰乱社会秩序四类行为逐项独立入参，是否构成违反治安管理行为另行入参并与行为析取合取，行为确立而治安构成未定时保留未定，处罚种类与幅度不在本结论内。"
     externalFacts := ["是否向社会散布地震预测意见", "是否向社会散布地震预报意见", "是否向社会散布地震预测意见、地震预报意见的评审结果", "是否在地震灾后过渡性安置、地震灾后恢复重建中扰乱社会秩序", "是否构成违反治安管理行为"] },
   fun disseminatedPrediction disseminatedForecast disseminatedReview disruptedOrder constitutesPublicSecurityViolation => ((((disseminatedPrediction.or disseminatedForecast).or disseminatedReview).or disruptedOrder).and constitutesPublicSecurityViolation)⟩

theorem article88_established :
    article88.expected .established .negated .negated .negated .established = .established ∧
      article88.expected .negated .negated .negated .established .established = .established := by
  decide

theorem article88_gates :
    article88.expected .established .negated .negated .negated .undetermined = .undetermined ∧
      article88.expected .established .negated .negated .negated .negated = .negated ∧
      article88.expected .negated .negated .negated .negated .established = .negated ∧
      article88.expected .undetermined .negated .negated .negated .established = .undetermined := by
  decide

theorem article88_characterization (disseminatedPrediction disseminatedForecast disseminatedReview disruptedOrder constitutesPublicSecurityViolation : FactStatus) :
    article88.expected disseminatedPrediction disseminatedForecast disseminatedReview disruptedOrder constitutesPublicSecurityViolation = .established ↔
      ((disseminatedPrediction = .established ∨ disseminatedForecast = .established ∨
          disseminatedReview = .established ∨ disruptedOrder = .established) ∧
        constitutesPublicSecurityViolation = .established) := by
  simp [article88, factStatus_or_established_iff, factStatus_and_established_iff, or_assoc]

@[legal_model] def article89 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 89, "1"⟩, "地震灾区的县级以上地方人民政府迟报、谎报、瞒报地震震情、灾情等信息的，由上级人民政府责令改正；对直接负责的主管人员和其他直接责任人员，依法给予处分。"⟩
     methods := [.literal]
     conclusion := "地震灾区的县级以上地方人民政府迟报、谎报或者瞒报地震震情、灾情等信息时，触发由上级人民政府责令改正，并触发对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第89条责令改正（第一项结论）与依法给予处分（第二项结论）；主体是否为地震灾区的县级以上地方人民政府与迟报、谎报、瞒报三类行为逐项独立入参，处分种类不在本结论内。"
     externalFacts := ["主体是否为地震灾区的县级以上地方人民政府", "是否迟报地震震情、灾情等信息", "是否谎报地震震情、灾情等信息", "是否瞒报地震震情、灾情等信息"] },
   fun isDisasterAreaCountyOrAboveGovernment delayedReport falseReport concealedReport => ⟨(isDisasterAreaCountyOrAboveGovernment.and ((delayedReport.or falseReport).or concealedReport)), (isDisasterAreaCountyOrAboveGovernment.and ((delayedReport.or falseReport).or concealedReport))⟩⟩

theorem article89_established :
    (article89.expected .established .established .negated .negated).firstTrigger = .established ∧
      (article89.expected .established .established .negated .negated).secondTrigger = .established ∧
      (article89.expected .established .negated .negated .established).firstTrigger = .established ∧
      (article89.expected .established .negated .negated .established).secondTrigger = .established := by
  decide

theorem article89_gates :
    (article89.expected .established .undetermined .negated .negated).firstTrigger = .undetermined ∧
      (article89.expected .established .undetermined .negated .negated).secondTrigger = .undetermined ∧
      (article89.expected .negated .established .negated .negated).firstTrigger = .negated ∧
      (article89.expected .negated .established .negated .negated).secondTrigger = .negated ∧
      (article89.expected .established .negated .negated .negated).firstTrigger = .negated ∧
      (article89.expected .established .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article89_characterization (isDisasterAreaCountyOrAboveGovernment delayedReport falseReport concealedReport : FactStatus) :
    ((article89.expected isDisasterAreaCountyOrAboveGovernment delayedReport falseReport concealedReport).firstTrigger = .established ↔
        (isDisasterAreaCountyOrAboveGovernment = .established ∧
          (delayedReport = .established ∨ falseReport = .established ∨
            concealedReport = .established))) ∧
      ((article89.expected isDisasterAreaCountyOrAboveGovernment delayedReport falseReport concealedReport).secondTrigger = .established ↔
        (isDisasterAreaCountyOrAboveGovernment = .established ∧
          (delayedReport = .established ∨ falseReport = .established ∨
            concealedReport = .established))) := by
  simp [article89, factStatus_or_established_iff, factStatus_and_established_iff, or_assoc]

@[legal_model] def article90 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 90, "1"⟩, "侵占、截留、挪用地震应急救援、地震灾后过渡性安置或者地震灾后恢复重建的资金、物资的，由财政部门、审计机关在各自职责范围内，责令改正，追回被侵占、截留、挪用的资金、物资；有违法所得的，没收违法所得；对单位给予警告或者通报批评；对直接负责的主管人员和其他直接责任人员，依法给予处分。"⟩
     methods := [.literal]
     conclusion := "侵占、截留或者挪用地震应急救援、地震灾后过渡性安置或者地震灾后恢复重建的资金、物资时，触发责令改正并追回被侵占、截留、挪用的资金、物资，触发对单位给予警告或者通报批评，触发对直接负责的主管人员和其他直接责任人员依法给予处分；有违法所得时另触发没收违法所得。"
     scopeNote := "只核第90条责令改正并追回资金、物资（第一项结论）、有违法所得时没收违法所得（第二项结论）、对单位给予警告或者通报批评（第三项结论）与依法给予处分（第四项结论）；侵占、截留、挪用三类行为与是否有违法所得逐项独立入参，违法所得未定时只影响第二项、不污染其余三项，警告与通报批评的选择、处分种类不在本结论内。"
     externalFacts := ["是否侵占地震应急救援、地震灾后过渡性安置或者地震灾后恢复重建的资金、物资", "是否截留地震应急救援、地震灾后过渡性安置或者地震灾后恢复重建的资金、物资", "是否挪用地震应急救援、地震灾后过渡性安置或者地震灾后恢复重建的资金、物资", "是否有违法所得"] },
   fun embezzled withheld misappropriated hasIllegalProceeds => ⟨((embezzled.or withheld).or misappropriated), (((embezzled.or withheld).or misappropriated).and hasIllegalProceeds), ((embezzled.or withheld).or misappropriated), ((embezzled.or withheld).or misappropriated)⟩⟩

theorem article90_established :
    (article90.expected .established .negated .negated .established).firstTrigger = .established ∧
      (article90.expected .established .negated .negated .established).secondTrigger = .established ∧
      (article90.expected .established .negated .negated .established).thirdTrigger = .established ∧
      (article90.expected .established .negated .negated .established).fourthTrigger = .established := by
  decide

theorem article90_gates :
    (article90.expected .established .negated .negated .undetermined).firstTrigger = .established ∧
      (article90.expected .established .negated .negated .undetermined).secondTrigger = .undetermined ∧
      (article90.expected .established .negated .negated .undetermined).thirdTrigger = .established ∧
      (article90.expected .established .negated .negated .undetermined).fourthTrigger = .established ∧
      (article90.expected .negated .negated .negated .established).firstTrigger = .negated ∧
      (article90.expected .negated .negated .negated .established).secondTrigger = .negated ∧
      (article90.expected .negated .negated .negated .established).thirdTrigger = .negated ∧
      (article90.expected .negated .negated .negated .established).fourthTrigger = .negated := by
  decide

theorem article90_characterization (embezzled withheld misappropriated hasIllegalProceeds : FactStatus) :
    ((article90.expected embezzled withheld misappropriated hasIllegalProceeds).firstTrigger = .established ↔
        (embezzled = .established ∨ withheld = .established ∨ misappropriated = .established)) ∧
      ((article90.expected embezzled withheld misappropriated hasIllegalProceeds).secondTrigger = .established ↔
        ((embezzled = .established ∨ withheld = .established ∨ misappropriated = .established) ∧
          hasIllegalProceeds = .established)) ∧
      ((article90.expected embezzled withheld misappropriated hasIllegalProceeds).thirdTrigger = .established ↔
        (embezzled = .established ∨ withheld = .established ∨ misappropriated = .established)) ∧
      ((article90.expected embezzled withheld misappropriated hasIllegalProceeds).fourthTrigger = .established ↔
        (embezzled = .established ∨ withheld = .established ∨ misappropriated = .established)) := by
  simp [article90, factStatus_or_established_iff, factStatus_and_established_iff, or_assoc]

@[legal_model] def article91 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_033", "2009-05-01", 91, "1"⟩, "违反本法规定，构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定且构成犯罪时，触发依法追究刑事责任；是否构成犯罪未定时刑事责任保留未定。"
     scopeNote := "只核第91条依法追究刑事责任的触发；是否违反本法规定与是否构成犯罪逐项独立入参，罪名与刑罚不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否构成犯罪"] },
   fun violatedThisLaw constitutesCrime => (violatedThisLaw.and constitutesCrime)⟩

theorem article91_established :
    article91.expected .established .established = .established := by
  decide

theorem article91_gates :
    article91.expected .established .undetermined = .undetermined ∧
      article91.expected .established .negated = .negated ∧
      article91.expected .negated .established = .negated := by
  decide

theorem article91_characterization (violatedThisLaw constitutesCrime : FactStatus) :
    article91.expected violatedThisLaw constitutesCrime = .established ↔
      (violatedThisLaw = .established ∧ constitutesCrime = .established) := by
  simp [article91, factStatus_and_established_iff]

end CnLaw.Semantics.Administrative.EarthquakeMitigation.PenaltyTriggers
