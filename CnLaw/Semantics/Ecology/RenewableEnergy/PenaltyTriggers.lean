import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国可再生能源法》第25、27、28、29、31条 · 优惠贷款资格、监督检查与法律责任触发、罚款幅度

2009年12月26日修正、2010年4月1日施行本（版本键
2010-04-01），全法共33条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Ecology.S014）。

本专题只核五条：第25条列入国家可再生能源产业发展指导
目录、符合信贷条件的可再生能源开发利用项目，金融机构
可以提供有财政贴息的优惠贷款的资格条件；第27条电力
企业真实、完整记载和保存资料并接受检查监督的义务，
与电力监管机构检查的程序和保密义务；第28条有该条所列
行为之一的责令改正、行政处分与构成犯罪的刑事责任；
第29条电网企业未按照规定完成收购可再生能源电量并
造成经济损失的赔偿、责令限期改正与拒不改正时经济损失
额一倍以下罚款的触发及幅度；第31条石油销售企业未
按照规定将符合国家标准的生物液体燃料纳入燃料销售
体系并造成经济损失的赔偿、责令限期改正与拒不改正时
经济损失额一倍以下罚款的触发及幅度。既有登记第20、
21、24、30条不重证；第26条在仓库固定镜像引文中仅存
末句「具体办法由国务院规定」、前句缺失，本专题不建模
第26条；第28条列举各项在镜像引文中缺失（引文止于
冒号），本专题只以「有该条所列行为之一」为入参、不逐项
建模列举内容；第32条定义在审专题涉及、第33条施行
不在本专题内，施行条款不另写本地日期比较。

并列主体、并列行为、并列处置逐项独立入参；附加事实
未定时只影响依赖该事实的结论，未定不塌陷为否定、也不
污染无关结论。「可以提供」只核资格条件成立，不编码为
金融机构必须提供贷款。金额一律以人民币分整数计，
经济损失额与拟定罚款任一为负数时幅度保留未定、不
落入否定分支；拟定罚款为零不编码为合规罚款，经济损失
额为零时不存在正数合规罚款。多项结论依次对应各模型
结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Ecology.RenewableEnergy.PenaltyTriggers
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

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article25 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_014", "2010-04-01", 25, "1"⟩, "对列入国家可再生能源产业发展指导目录、符合信贷条件的可再生能源开发利用项目，金融机构可以提供有财政贴息的优惠贷款。"⟩
     methods := [.literal]
     conclusion := "项目列入国家可再生能源产业发展指导目录、符合信贷条件且为可再生能源开发利用项目时，金融机构可以提供有财政贴息优惠贷款的资格条件成立。"
     scopeNote := "只核第25条可以提供有财政贴息优惠贷款的资格条件；是否列入国家可再生能源产业发展指导目录、是否符合信贷条件、是否为可再生能源开发利用项目逐项独立入参，「可以」为裁量授权、本结论不编码为金融机构必须提供贷款，贴息比例与贷款条件不在本结论内。"
     externalFacts := ["项目是否列入国家可再生能源产业发展指导目录", "项目是否符合信贷条件", "项目是否为可再生能源开发利用项目"] },
   fun listedInCatalog meetsCreditConditions isRenewableProject =>
     ((listedInCatalog.and meetsCreditConditions).and isRenewableProject)⟩

theorem article25_established :
    article25.expected .established .established .established = .established := by
  decide

theorem article25_gates :
    article25.expected .established .established .undetermined = .undetermined ∧
      article25.expected .established .negated .established = .negated ∧
      article25.expected .negated .established .established = .negated := by
  decide

theorem article25_characterization
    (listedInCatalog meetsCreditConditions isRenewableProject : FactStatus) :
    article25.expected listedInCatalog meetsCreditConditions isRenewableProject =
        .established ↔
      (listedInCatalog = .established ∧ meetsCreditConditions = .established ∧
        isRenewableProject = .established) := by
  simp [article25, factStatus_and_established_iff, and_assoc]

@[legal_model] def article27 :
    LegalModel (FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_07_014", "2010-04-01", 27, "1"⟩, "电力企业应当真实、完整地记载和保存可再生能源发电的有关资料，并接受电力监管机构的检查和监督。"⟩
     methods := [.literal]
     conclusion := "主体为电力企业时，触发真实、完整地记载和保存可再生能源发电有关资料的义务，并触发接受电力监管机构检查和监督的义务。"
     scopeNote := "只核第27条第1款记载和保存资料义务（第一项结论）与接受检查和监督义务（第二项结论）的触发；主体是否为电力企业为单一入参，资料的具体范围与保存期限不在本结论内。"
     externalFacts := ["主体是否为电力企业"] },
   fun isPowerEnterprise => ⟨isPowerEnterprise, isPowerEnterprise⟩⟩

theorem article27_established :
    (article27.expected .established).firstTrigger = .established ∧
      (article27.expected .established).secondTrigger = .established := by
  decide

theorem article27_gates :
    (article27.expected .undetermined).firstTrigger = .undetermined ∧
      (article27.expected .undetermined).secondTrigger = .undetermined ∧
      (article27.expected .negated).firstTrigger = .negated ∧
      (article27.expected .negated).secondTrigger = .negated := by
  decide

theorem article27_characterization (isPowerEnterprise : FactStatus) :
    ((article27.expected isPowerEnterprise).firstTrigger = .established ↔
        isPowerEnterprise = .established) ∧
      ((article27.expected isPowerEnterprise).secondTrigger = .established ↔
        isPowerEnterprise = .established) := by
  simp [article27]

@[legal_model] def article27Inspection :
    LegalModel (FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_07_014", "2010-04-01", 27, "2"⟩, "电力监管机构进行检查时，应当依照规定的程序进行，并为被检查单位保守商业秘密和其他秘密。"⟩
     methods := [.literal]
     conclusion := "电力监管机构进行检查时，触发依照规定的程序进行的义务，并触发为被检查单位保守商业秘密和其他秘密的义务。"
     scopeNote := "只核第27条第2款依照规定的程序进行检查义务（第一项结论）与保守商业秘密和其他秘密义务（第二项结论）的触发；电力监管机构是否进行检查为单一入参，规定程序的具体内容与秘密范围不在本结论内。"
     externalFacts := ["电力监管机构是否进行检查"] },
   fun conductingInspection => ⟨conductingInspection, conductingInspection⟩⟩

theorem article27Inspection_established :
    (article27Inspection.expected .established).firstTrigger = .established ∧
      (article27Inspection.expected .established).secondTrigger = .established := by
  decide

theorem article27Inspection_gates :
    (article27Inspection.expected .undetermined).firstTrigger = .undetermined ∧
      (article27Inspection.expected .undetermined).secondTrigger = .undetermined ∧
      (article27Inspection.expected .negated).firstTrigger = .negated ∧
      (article27Inspection.expected .negated).secondTrigger = .negated := by
  decide

theorem article27Inspection_characterization (conductingInspection : FactStatus) :
    ((article27Inspection.expected conductingInspection).firstTrigger = .established ↔
        conductingInspection = .established) ∧
      ((article27Inspection.expected conductingInspection).secondTrigger = .established ↔
        conductingInspection = .established) := by
  simp [article27Inspection]

@[legal_model] def article28 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_07_014", "2010-04-01", 28, "1"⟩, "违反本法规定，有下列行为之一的，由本级人民政府或者上级人民政府有关部门责令改正，对负有责任的主管人员和其他直接责任人员依法给予行政处分；构成犯罪的，依法追究刑事责任："⟩
     methods := [.literal]
     conclusion := "有第28条所列行为之一时，触发责令改正，并触发对负有责任的主管人员和其他直接责任人员依法给予行政处分；该行为构成犯罪时，另触发依法追究刑事责任。"
     scopeNote := "只核第28条责令改正（第一项结论）、依法给予行政处分（第二项结论）与构成犯罪时依法追究刑事责任（第三项结论）；是否有该条所列行为之一与该行为是否构成犯罪逐项独立入参，仓库固定镜像该条引文止于冒号、未含列举各项，故列举内容不在本专题内、不逐项建模，行政处分种类与罪名刑罚不在本结论内。"
     externalFacts := ["是否有第28条所列行为之一", "该行为是否构成犯罪"] },
   fun listedAct constitutesCrime =>
     ⟨listedAct, listedAct, (listedAct.and constitutesCrime)⟩⟩

theorem article28_established :
    (article28.expected .established .established).firstTrigger = .established ∧
      (article28.expected .established .established).secondTrigger = .established ∧
      (article28.expected .established .established).thirdTrigger = .established := by
  decide

theorem article28_gates :
    (article28.expected .established .undetermined).firstTrigger = .established ∧
      (article28.expected .established .undetermined).secondTrigger = .established ∧
      (article28.expected .established .undetermined).thirdTrigger = .undetermined ∧
      (article28.expected .established .negated).thirdTrigger = .negated ∧
      (article28.expected .negated .established).firstTrigger = .negated ∧
      (article28.expected .negated .established).thirdTrigger = .negated := by
  decide

theorem article28_characterization (listedAct constitutesCrime : FactStatus) :
    ((article28.expected listedAct constitutesCrime).firstTrigger = .established ↔
        listedAct = .established) ∧
      ((article28.expected listedAct constitutesCrime).secondTrigger = .established ↔
        listedAct = .established) ∧
      ((article28.expected listedAct constitutesCrime).thirdTrigger = .established ↔
        (listedAct = .established ∧ constitutesCrime = .established)) := by
  simp [article28, factStatus_and_established_iff]

@[legal_model] def article29 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_07_014", "2010-04-01", 29, "1"⟩, "违反本法第十四条规定，电网企业未按照规定完成收购可再生能源电量，造成可再生能源发电企业经济损失的，应当承担赔偿责任，并由国家电力监管机构责令限期改正；拒不改正的，处以可再生能源发电企业经济损失额一倍以下的罚款。"⟩
     methods := [.literal]
     conclusion := "电网企业未按照规定完成收购可再生能源电量并造成可再生能源发电企业经济损失时，触发承担赔偿责任，并触发由国家电力监管机构责令限期改正；拒不改正时，另触发处以可再生能源发电企业经济损失额一倍以下罚款。"
     scopeNote := "只核第29条承担赔偿责任（第一项结论）、责令限期改正（第二项结论）与拒不改正时罚款（第三项结论）的触发；主体是否为电网企业、是否未按照规定完成收购可再生能源电量、是否造成可再生能源发电企业经济损失、是否拒不改正逐项独立入参，赔偿数额与罚款幅度另由 article29FineBand 核对幅度、赔偿数额不在本结论内。"
     externalFacts := ["主体是否为电网企业", "是否未按照规定完成收购可再生能源电量", "是否造成可再生能源发电企业经济损失", "是否拒不改正"] },
   fun isGridEnterprise failedToPurchase lossCaused refusesCorrection =>
     let base := ((isGridEnterprise.and failedToPurchase).and lossCaused)
     ⟨base, base, (base.and refusesCorrection)⟩⟩

theorem article29_established :
    (article29.expected .established .established .established .established).firstTrigger =
        .established ∧
      (article29.expected .established .established .established .established).secondTrigger =
        .established ∧
      (article29.expected .established .established .established .established).thirdTrigger =
        .established := by
  decide

theorem article29_gates :
    (article29.expected .established .established .established .undetermined).firstTrigger =
        .established ∧
      (article29.expected .established .established .established .undetermined).secondTrigger =
        .established ∧
      (article29.expected .established .established .established .undetermined).thirdTrigger =
        .undetermined ∧
      (article29.expected .established .established .undetermined .established).firstTrigger =
        .undetermined ∧
      (article29.expected .established .established .undetermined .established).thirdTrigger =
        .undetermined ∧
      (article29.expected .negated .established .established .established).firstTrigger =
        .negated ∧
      (article29.expected .established .negated .established .established).thirdTrigger =
        .negated := by
  decide

theorem article29_characterization
    (isGridEnterprise failedToPurchase lossCaused refusesCorrection : FactStatus) :
    ((article29.expected isGridEnterprise failedToPurchase lossCaused
        refusesCorrection).firstTrigger = .established ↔
        (isGridEnterprise = .established ∧ failedToPurchase = .established ∧
          lossCaused = .established)) ∧
      ((article29.expected isGridEnterprise failedToPurchase lossCaused
        refusesCorrection).secondTrigger = .established ↔
        (isGridEnterprise = .established ∧ failedToPurchase = .established ∧
          lossCaused = .established)) ∧
      ((article29.expected isGridEnterprise failedToPurchase lossCaused
        refusesCorrection).thirdTrigger = .established ↔
        (isGridEnterprise = .established ∧ failedToPurchase = .established ∧
          lossCaused = .established ∧ refusesCorrection = .established)) := by
  simp [article29, factStatus_and_established_iff, and_assoc]

@[legal_model] def article29FineBand :
    LegalModel (Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_014", "2010-04-01", 29, "1"⟩, "拒不改正的，处以可再生能源发电企业经济损失额一倍以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款为正数且不超过可再生能源发电企业经济损失额时幅度合规确立；恰为经济损失额在内，经济损失额为零时不存在正数合规罚款。"
     scopeNote := "只核第29条经济损失额一倍以下罚款的幅度；可再生能源发电企业经济损失额与拟定罚款以人民币分整数逐项独立入参，任一为负数时保留未定、不落入否定分支，拟定罚款为零不编码为合规罚款，是否触发罚款不在本结论内。"
     externalFacts := ["可再生能源发电企业经济损失额（人民币分）", "拟定罚款金额（人民币分）"] },
   fun lossCents fineCents =>
     if lossCents < 0 ∨ fineCents < 0 then .undetermined
     else if 1 ≤ fineCents ∧ fineCents ≤ lossCents
         then .established else .negated⟩

theorem article29FineBand_established :
    article29FineBand.expected 100000 1 = .established ∧
      article29FineBand.expected 100000 100000 = .established := by
  decide

theorem article29FineBand_gates :
    article29FineBand.expected 100000 100001 = .negated ∧
      article29FineBand.expected 100000 0 = .negated ∧
      article29FineBand.expected 0 1 = .negated ∧
      article29FineBand.expected (-1) 1 = .undetermined ∧
      article29FineBand.expected 100000 (-1) = .undetermined := by
  decide

theorem article29FineBand_characterization (lossCents fineCents : Int)
    (hloss : 0 ≤ lossCents) (hfine : 0 ≤ fineCents) :
    article29FineBand.expected lossCents fineCents = .established ↔
      1 ≤ fineCents ∧ fineCents ≤ lossCents := by
  have h : ¬ (lossCents < 0 ∨ fineCents < 0) := by omega
  by_cases hc : 1 ≤ fineCents ∧ fineCents ≤ lossCents <;>
    simp [article29FineBand, h, hc]

@[legal_model] def article31 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_07_014", "2010-04-01", 31, "1"⟩, "违反本法第十六条第三款规定，石油销售企业未按照规定将符合国家标准的生物液体燃料纳入其燃料销售体系，造成生物液体燃料生产企业经济损失的，应当承担赔偿责任，并由国务院能源主管部门或者省级人民政府管理能源工作的部门责令限期改正；拒不改正的，处以生物液体燃料生产企业经济损失额一倍以下的罚款。"⟩
     methods := [.literal]
     conclusion := "石油销售企业未按照规定将符合国家标准的生物液体燃料纳入其燃料销售体系并造成生物液体燃料生产企业经济损失时，触发承担赔偿责任，并触发责令限期改正；拒不改正时，另触发处以生物液体燃料生产企业经济损失额一倍以下罚款。"
     scopeNote := "只核第31条承担赔偿责任（第一项结论）、责令限期改正（第二项结论）与拒不改正时罚款（第三项结论）的触发；主体是否为石油销售企业、是否未按照规定将符合国家标准的生物液体燃料纳入其燃料销售体系、是否造成生物液体燃料生产企业经济损失、是否拒不改正逐项独立入参，罚款幅度另由 article31FineBand 核对、赔偿数额不在本结论内。"
     externalFacts := ["主体是否为石油销售企业", "是否未按照规定将符合国家标准的生物液体燃料纳入其燃料销售体系", "是否造成生物液体燃料生产企业经济损失", "是否拒不改正"] },
   fun isPetroleumSalesEnterprise failedToIncludeFuel lossCaused refusesCorrection =>
     let base := ((isPetroleumSalesEnterprise.and failedToIncludeFuel).and lossCaused)
     ⟨base, base, (base.and refusesCorrection)⟩⟩

theorem article31_established :
    (article31.expected .established .established .established .established).firstTrigger =
        .established ∧
      (article31.expected .established .established .established .established).secondTrigger =
        .established ∧
      (article31.expected .established .established .established .established).thirdTrigger =
        .established := by
  decide

theorem article31_gates :
    (article31.expected .established .established .established .undetermined).firstTrigger =
        .established ∧
      (article31.expected .established .established .established .undetermined).secondTrigger =
        .established ∧
      (article31.expected .established .established .established .undetermined).thirdTrigger =
        .undetermined ∧
      (article31.expected .established .established .undetermined .established).firstTrigger =
        .undetermined ∧
      (article31.expected .established .established .undetermined .established).thirdTrigger =
        .undetermined ∧
      (article31.expected .negated .established .established .established).firstTrigger =
        .negated ∧
      (article31.expected .established .negated .established .established).thirdTrigger =
        .negated := by
  decide

theorem article31_characterization
    (isPetroleumSalesEnterprise failedToIncludeFuel lossCaused refusesCorrection :
      FactStatus) :
    ((article31.expected isPetroleumSalesEnterprise failedToIncludeFuel lossCaused
        refusesCorrection).firstTrigger = .established ↔
        (isPetroleumSalesEnterprise = .established ∧
          failedToIncludeFuel = .established ∧ lossCaused = .established)) ∧
      ((article31.expected isPetroleumSalesEnterprise failedToIncludeFuel lossCaused
        refusesCorrection).secondTrigger = .established ↔
        (isPetroleumSalesEnterprise = .established ∧
          failedToIncludeFuel = .established ∧ lossCaused = .established)) ∧
      ((article31.expected isPetroleumSalesEnterprise failedToIncludeFuel lossCaused
        refusesCorrection).thirdTrigger = .established ↔
        (isPetroleumSalesEnterprise = .established ∧
          failedToIncludeFuel = .established ∧ lossCaused = .established ∧
          refusesCorrection = .established)) := by
  simp [article31, factStatus_and_established_iff, and_assoc]

@[legal_model] def article31FineBand :
    LegalModel (Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_014", "2010-04-01", 31, "1"⟩, "拒不改正的，处以生物液体燃料生产企业经济损失额一倍以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款为正数且不超过生物液体燃料生产企业经济损失额时幅度合规确立；恰为经济损失额在内，经济损失额为零时不存在正数合规罚款。"
     scopeNote := "只核第31条经济损失额一倍以下罚款的幅度；生物液体燃料生产企业经济损失额与拟定罚款以人民币分整数逐项独立入参，任一为负数时保留未定、不落入否定分支，拟定罚款为零不编码为合规罚款，是否触发罚款不在本结论内。"
     externalFacts := ["生物液体燃料生产企业经济损失额（人民币分）", "拟定罚款金额（人民币分）"] },
   fun lossCents fineCents =>
     if lossCents < 0 ∨ fineCents < 0 then .undetermined
     else if 1 ≤ fineCents ∧ fineCents ≤ lossCents
         then .established else .negated⟩

theorem article31FineBand_established :
    article31FineBand.expected 100000 1 = .established ∧
      article31FineBand.expected 100000 100000 = .established := by
  decide

theorem article31FineBand_gates :
    article31FineBand.expected 100000 100001 = .negated ∧
      article31FineBand.expected 100000 0 = .negated ∧
      article31FineBand.expected 0 1 = .negated ∧
      article31FineBand.expected (-1) 1 = .undetermined ∧
      article31FineBand.expected 100000 (-1) = .undetermined := by
  decide

theorem article31FineBand_characterization (lossCents fineCents : Int)
    (hloss : 0 ≤ lossCents) (hfine : 0 ≤ fineCents) :
    article31FineBand.expected lossCents fineCents = .established ↔
      1 ≤ fineCents ∧ fineCents ≤ lossCents := by
  have h : ¬ (lossCents < 0 ∨ fineCents < 0) := by omega
  by_cases hc : 1 ≤ fineCents ∧ fineCents ≤ lossCents <;>
    simp [article31FineBand, h, hc]

end CnLaw.Semantics.Ecology.RenewableEnergy.PenaltyTriggers
