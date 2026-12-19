import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国价格法》第24、25、32、33、35、36、37、38、42、46条 · 价格公布调整、监督检查与剩余罚则

1997年12月29日通过、1998年5月1日施行本（版本键
1998-05-01），全法共48条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Economic.S030）。

本专题只核十条：第24条政府指导价、政府定价公布；
第25条第1款适用范围与价格水平适时调整；第32条干预
措施、紧急措施及时解除；第33条县级以上价格主管部门
监督检查与行政处罚；第35条经营者如实提供资料；第36条
价格工作人员两项禁止；第37条第1款社会监督；第38条
第2款举报权与鼓励保密；第42条违反明码标价规定的
责令改正、没收违法所得与五千元以下罚款；第46条价格
工作人员构成犯罪与尚不构成犯罪的分流。既有登记第19、
20、22、44、45、47条不重证；在审工作已覆盖的第14、
18、23、30、31、34、39、40、41、43条不在本专题内；
第25条第2款、第37条第2款、第38条第1款不在本专题内；
第48条施行不在本专题内，施行条款不另写本地日期比较。

并列主体、并列行为、并列处置逐项独立入参；附加事实
未定时只影响依赖该事实的结论，未定不塌陷为否定、也不
污染无关结论，强三值析取中任一分支确立时结论即确立，
第46条构成犯罪未定时刑事责任与处分两项均保留未定。
金额一律以人民币分整数计，负数保留未定、不落入否定
分支。多项结论依次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Economic.Price.SupervisionAndRemainingPenalties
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

@[legal_auxiliary "三值析取确证条件，供并列主体与并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值否定确证条件，供尚不构成犯罪分流的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]


@[legal_model] def article24 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 24, "1"⟩, "政府指导价、政府定价制定后，由制定价格的部门向消费者、经营者公布。"⟩
     methods := [.literal]
     conclusion := "政府指导价或者政府定价制定后，制定价格的部门负有向消费者公布的义务，也负有向经营者公布的义务；两类价格任一制定即触发两项公布义务。"
     scopeNote := "只核第24条制定价格的部门向消费者公布（第一项结论）与向经营者公布（第二项结论）两项义务；政府指导价与政府定价逐项独立入参，公布方式、公布时限与未公布的责任不在本结论内。"
     externalFacts := ["政府指导价是否已经制定", "政府定价是否已经制定"] },
   fun guidancePriceFormulated governmentPriceFormulated => ⟨(guidancePriceFormulated.or governmentPriceFormulated), (guidancePriceFormulated.or governmentPriceFormulated)⟩⟩

theorem article24_established :
    (article24.expected .established .established).firstTrigger = .established ∧
      (article24.expected .established .established).secondTrigger = .established := by
  decide

theorem article24_gates :
    (article24.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article24.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article24.expected .negated .negated).firstTrigger = .negated ∧
      (article24.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article24_characterization (guidancePriceFormulated : FactStatus) (governmentPriceFormulated : FactStatus) :
    ((article24.expected guidancePriceFormulated governmentPriceFormulated).firstTrigger = .established ↔
        (guidancePriceFormulated = .established ∨ governmentPriceFormulated = .established)) ∧
      ((article24.expected guidancePriceFormulated governmentPriceFormulated).secondTrigger = .established ↔
        (guidancePriceFormulated = .established ∨ governmentPriceFormulated = .established)) := by
  simp [article24, factStatus_or_established_iff]

@[legal_model] def article25 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 25, "1"⟩, "政府指导价、政府定价的具体适用范围、价格水平，应当根据经济运行情况，按照规定的定价权限和程序适时调整。"⟩
     methods := [.literal]
     conclusion := "根据经济运行情况并按照规定的定价权限和程序时，政府指导价、政府定价的具体适用范围应当适时调整，价格水平也应当适时调整；两项调整均以该双重依据为前提。"
     scopeNote := "只核第25条第1款具体适用范围适时调整（第一项结论）与价格水平适时调整（第二项结论）；根据经济运行情况与按照规定的定价权限和程序逐项独立入参，任一未定时两项调整均保留未定，调整的具体时点与幅度属裁量、不在本结论内，第2款提出调整建议不在本专题内。"
     externalFacts := ["是否根据经济运行情况", "是否按照规定的定价权限和程序"] },
   fun accordingToEconomicOperation accordingToPricingAuthorityAndProcedure => ⟨(accordingToEconomicOperation.and accordingToPricingAuthorityAndProcedure), (accordingToEconomicOperation.and accordingToPricingAuthorityAndProcedure)⟩⟩

theorem article25_established :
    (article25.expected .established .established).firstTrigger = .established ∧
      (article25.expected .established .established).secondTrigger = .established := by
  decide

theorem article25_gates :
    (article25.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article25.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article25.expected .negated .negated).firstTrigger = .negated ∧
      (article25.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article25_characterization (accordingToEconomicOperation : FactStatus) (accordingToPricingAuthorityAndProcedure : FactStatus) :
    ((article25.expected accordingToEconomicOperation accordingToPricingAuthorityAndProcedure).firstTrigger = .established ↔
        (accordingToEconomicOperation = .established ∧ accordingToPricingAuthorityAndProcedure = .established)) ∧
      ((article25.expected accordingToEconomicOperation accordingToPricingAuthorityAndProcedure).secondTrigger = .established ↔
        (accordingToEconomicOperation = .established ∧ accordingToPricingAuthorityAndProcedure = .established)) := by
  simp [article25, factStatus_and_established_iff]

@[legal_model] def article32 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 32, "1"⟩, "依照本法第三十条、第三十一条的规定实行干预措施、紧急措施的情形消除后，应当及时解除干预措施、紧急措施。"⟩
     methods := [.literal]
     conclusion := "依照本法第三十条实行干预措施的情形消除后，应当及时解除干预措施；依照本法第三十一条实行紧急措施的情形消除后，应当及时解除紧急措施；两类措施的解除分别以各自情形消除为前提。"
     scopeNote := "只核第32条及时解除干预措施（第一项结论）与及时解除紧急措施（第二项结论）；干预措施是否依照第三十条实行、其实行情形是否消除、紧急措施是否依照第三十一条实行、其实行情形是否消除逐项独立入参，一类措施情形未消除不影响另一类解除结论，及时的具体时限不在本结论内。"
     externalFacts := ["是否依照本法第三十条实行干预措施", "实行干预措施的情形是否消除", "是否依照本法第三十一条实行紧急措施", "实行紧急措施的情形是否消除"] },
   fun interventionImplementedUnderArticle30 interventionCircumstanceEliminated emergencyImplementedUnderArticle31 emergencyCircumstanceEliminated => ⟨(interventionImplementedUnderArticle30.and interventionCircumstanceEliminated), (emergencyImplementedUnderArticle31.and emergencyCircumstanceEliminated)⟩⟩

theorem article32_established :
    (article32.expected .established .established .established .established).firstTrigger = .established ∧
      (article32.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article32_gates :
    (article32.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article32.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article32.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article32.expected .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article32_characterization (interventionImplementedUnderArticle30 : FactStatus) (interventionCircumstanceEliminated : FactStatus) (emergencyImplementedUnderArticle31 : FactStatus) (emergencyCircumstanceEliminated : FactStatus) :
    ((article32.expected interventionImplementedUnderArticle30 interventionCircumstanceEliminated emergencyImplementedUnderArticle31 emergencyCircumstanceEliminated).firstTrigger = .established ↔
        (interventionImplementedUnderArticle30 = .established ∧ interventionCircumstanceEliminated = .established)) ∧
      ((article32.expected interventionImplementedUnderArticle30 interventionCircumstanceEliminated emergencyImplementedUnderArticle31 emergencyCircumstanceEliminated).secondTrigger = .established ↔
        (emergencyImplementedUnderArticle31 = .established ∧ emergencyCircumstanceEliminated = .established)) := by
  simp [article32, factStatus_and_established_iff]

@[legal_model] def article33 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 33, "1"⟩, "县级以上各级人民政府价格主管部门，依法对价格活动进行监督检查，并依照本法的规定对价格违法行为实施行政处罚。"⟩
     methods := [.literal]
     conclusion := "县级以上各级人民政府价格主管部门依法对价格活动进行监督检查；存在价格违法行为时，该主管部门依照本法的规定对价格违法行为实施行政处罚。"
     scopeNote := "只核第33条县级以上各级人民政府价格主管部门对价格活动进行监督检查（第一项结论）与对价格违法行为实施行政处罚（第二项结论）；主体资格与价格违法行为是否存在逐项独立入参，价格违法行为未定时只影响处罚一项，具体处罚种类与幅度看各罚则条款、不在本结论内。"
     externalFacts := ["是否为县级以上各级人民政府价格主管部门", "是否存在价格违法行为"] },
   fun countyOrAbovePriceDepartment priceViolationExists => ⟨countyOrAbovePriceDepartment, (countyOrAbovePriceDepartment.and priceViolationExists)⟩⟩

theorem article33_established :
    (article33.expected .established .established).firstTrigger = .established ∧
      (article33.expected .established .established).secondTrigger = .established := by
  decide

theorem article33_gates :
    (article33.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article33.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article33.expected .negated .negated).firstTrigger = .negated ∧
      (article33.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article33_characterization (countyOrAbovePriceDepartment : FactStatus) (priceViolationExists : FactStatus) :
    ((article33.expected countyOrAbovePriceDepartment priceViolationExists).firstTrigger = .established ↔
        countyOrAbovePriceDepartment = .established) ∧
      ((article33.expected countyOrAbovePriceDepartment priceViolationExists).secondTrigger = .established ↔
        (countyOrAbovePriceDepartment = .established ∧ priceViolationExists = .established)) := by
  simp [article33, factStatus_and_established_iff]

@[legal_model] def article35 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 35, "1"⟩, "经营者接受政府价格主管部门的监督检查时，应当如实提供价格监督检查所必需的帐簿、单据、凭证、文件以及其他资料。"⟩
     methods := [.literal]
     conclusion := "经营者接受政府价格主管部门的监督检查时，应当如实提供价格监督检查所必需的帐簿、单据、凭证、文件以及其他资料。"
     scopeNote := "只核第35条经营者接受监督检查时如实提供必需资料的义务；主体是否为经营者与是否正在接受政府价格主管部门的监督检查逐项独立入参，必需资料的具体范围认定与拒绝提供、提供虚假资料的责任不在本结论内。"
     externalFacts := ["是否为经营者", "是否接受政府价格主管部门的监督检查"] },
   fun isBusinessOperator acceptingPriceDepartmentSupervision => (isBusinessOperator.and acceptingPriceDepartmentSupervision)⟩

theorem article35_established :
    article35.expected .established .established = .established := by
  decide

theorem article35_gates :
    article35.expected .undetermined .undetermined = .undetermined ∧
      article35.expected .negated .negated = .negated := by
  decide

theorem article35_characterization (isBusinessOperator : FactStatus) (acceptingPriceDepartmentSupervision : FactStatus) :
    (article35.expected isBusinessOperator acceptingPriceDepartmentSupervision = .established ↔
        (isBusinessOperator = .established ∧ acceptingPriceDepartmentSupervision = .established)) := by
  simp [article35, factStatus_and_established_iff]

@[legal_model] def article36 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 36, "1"⟩, "政府部门价格工作人员不得将依法取得的资料或者了解的情况用于依法进行价格管理以外的任何其他目的，不得泄露当事人的商业秘密。"⟩
     methods := [.literal]
     conclusion := "政府部门价格工作人员将依法取得的资料或者了解的情况用于依法进行价格管理以外的任何其他目的时，触发第一项禁止的违反；泄露当事人的商业秘密时，触发第二项禁止的违反。"
     scopeNote := "只核第36条两项禁止的违反触发，依次为将依法取得的资料或者了解的情况用于价格管理以外目的、泄露当事人的商业秘密；主体是否为政府部门价格工作人员与两类行为逐项独立入参，违反后的处分与刑事责任看第46条、不在本结论内。"
     externalFacts := ["是否为政府部门价格工作人员", "是否将依法取得的资料或者了解的情况用于依法进行价格管理以外的任何其他目的", "是否泄露当事人的商业秘密"] },
   fun isGovernmentPriceStaff usedMaterialsForOtherPurpose leakedTradeSecret => ⟨(isGovernmentPriceStaff.and usedMaterialsForOtherPurpose), (isGovernmentPriceStaff.and leakedTradeSecret)⟩⟩

theorem article36_established :
    (article36.expected .established .established .established).firstTrigger = .established ∧
      (article36.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article36_gates :
    (article36.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article36.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article36.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article36.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article36_characterization (isGovernmentPriceStaff : FactStatus) (usedMaterialsForOtherPurpose : FactStatus) (leakedTradeSecret : FactStatus) :
    ((article36.expected isGovernmentPriceStaff usedMaterialsForOtherPurpose leakedTradeSecret).firstTrigger = .established ↔
        (isGovernmentPriceStaff = .established ∧ usedMaterialsForOtherPurpose = .established)) ∧
      ((article36.expected isGovernmentPriceStaff usedMaterialsForOtherPurpose leakedTradeSecret).secondTrigger = .established ↔
        (isGovernmentPriceStaff = .established ∧ leakedTradeSecret = .established)) := by
  simp [article36, factStatus_and_established_iff]

@[legal_model] def article37 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 37, "1"⟩, "消费者组织、职工价格监督组织、居民委员会、村民委员会等组织以及消费者，有权对价格行为进行社会监督。"⟩
     methods := [.literal]
     conclusion := "消费者组织、职工价格监督组织、居民委员会、村民委员会等组织以及消费者有权对价格行为进行社会监督。"
     scopeNote := "只核第37条第1款第一句社会监督权；消费者组织、职工价格监督组织、居民委员会、村民委员会、等其他组织与消费者逐项独立入参，社会监督的具体方式、政府价格主管部门充分发挥群众价格监督作用另由 article37DepartmentDuty 核对，第2款新闻单位舆论监督不在本专题内。"
     externalFacts := ["是否为消费者组织", "是否为职工价格监督组织", "是否为居民委员会", "是否为村民委员会", "是否为等其他组织", "是否为消费者"] },
   fun isConsumerOrganization isEmployeePriceSupervisionOrganization isResidentsCommittee isVillagersCommittee isOtherOrganization isConsumer => (((isConsumerOrganization.or isEmployeePriceSupervisionOrganization).or (isResidentsCommittee.or isVillagersCommittee)).or (isOtherOrganization.or isConsumer))⟩

theorem article37_established :
    article37.expected .established .established .established .established .established .established = .established := by
  decide

theorem article37_gates :
    article37.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article37.expected .negated .negated .negated .negated .negated .negated = .negated := by
  decide

theorem article37_characterization (isConsumerOrganization : FactStatus) (isEmployeePriceSupervisionOrganization : FactStatus) (isResidentsCommittee : FactStatus) (isVillagersCommittee : FactStatus) (isOtherOrganization : FactStatus) (isConsumer : FactStatus) :
    (article37.expected isConsumerOrganization isEmployeePriceSupervisionOrganization isResidentsCommittee isVillagersCommittee isOtherOrganization isConsumer = .established ↔
        (((isConsumerOrganization = .established ∨ isEmployeePriceSupervisionOrganization = .established) ∨ (isResidentsCommittee = .established ∨ isVillagersCommittee = .established)) ∨ (isOtherOrganization = .established ∨ isConsumer = .established))) := by
  simp [article37, factStatus_or_established_iff]

@[legal_model] def article38 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 38, "2"⟩, "任何单位和个人均有权对价格违法行为进行举报。"⟩
     methods := [.literal]
     conclusion := "任何单位和个人均有权对价格违法行为进行举报。"
     scopeNote := "只核第38条第2款第一句举报权；举报主体为单位与举报主体为个人逐项独立入参，政府价格主管部门鼓励与保密义务另由 article38DepartmentDuty 核对，第1款举报制度建立不在本专题内。"
     externalFacts := ["举报主体是否为单位", "举报主体是否为个人"] },
   fun reporterIsUnit reporterIsIndividual => (reporterIsUnit.or reporterIsIndividual)⟩

theorem article38_established :
    article38.expected .established .established = .established := by
  decide

theorem article38_gates :
    article38.expected .undetermined .undetermined = .undetermined ∧
      article38.expected .negated .negated = .negated := by
  decide

theorem article38_characterization (reporterIsUnit : FactStatus) (reporterIsIndividual : FactStatus) :
    (article38.expected reporterIsUnit reporterIsIndividual = .established ↔
        (reporterIsUnit = .established ∨ reporterIsIndividual = .established)) := by
  simp [article38, factStatus_or_established_iff]

@[legal_model] def article42 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 42, "1"⟩, "经营者违反明码标价规定的，责令改正，没收违法所得，可以并处五千元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "经营者违反明码标价规定时，触发责令改正，触发没收违法所得，并触发可以并处五千元以下罚款。"
     scopeNote := "只核第42条责令改正（第一项结论）、没收违法所得（第二项结论）、可以并处五千元以下罚款（第三项结论）；主体是否为经营者与是否违反明码标价规定逐项独立入参，罚款为可以并处、是否实际处属裁量，罚款上限另由 article42Fine 核对，违法所得数额不在本结论内。"
     externalFacts := ["是否为经营者", "是否违反明码标价规定"] },
   fun isBusinessOperator violatedClearPriceMarking => ⟨(isBusinessOperator.and violatedClearPriceMarking), (isBusinessOperator.and violatedClearPriceMarking), (isBusinessOperator.and violatedClearPriceMarking)⟩⟩

theorem article42_established :
    (article42.expected .established .established).firstTrigger = .established ∧
      (article42.expected .established .established).secondTrigger = .established ∧
      (article42.expected .established .established).thirdTrigger = .established := by
  decide

theorem article42_gates :
    (article42.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article42.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article42.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article42.expected .negated .negated).firstTrigger = .negated ∧
      (article42.expected .negated .negated).secondTrigger = .negated ∧
      (article42.expected .negated .negated).thirdTrigger = .negated := by
  decide

theorem article42_characterization (isBusinessOperator : FactStatus) (violatedClearPriceMarking : FactStatus) :
    ((article42.expected isBusinessOperator violatedClearPriceMarking).firstTrigger = .established ↔
        (isBusinessOperator = .established ∧ violatedClearPriceMarking = .established)) ∧
      ((article42.expected isBusinessOperator violatedClearPriceMarking).secondTrigger = .established ↔
        (isBusinessOperator = .established ∧ violatedClearPriceMarking = .established)) ∧
      ((article42.expected isBusinessOperator violatedClearPriceMarking).thirdTrigger = .established ↔
        (isBusinessOperator = .established ∧ violatedClearPriceMarking = .established)) := by
  simp [article42, factStatus_and_established_iff]

@[legal_model] def article37DepartmentDuty :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 37, "1"⟩, "政府价格主管部门应当充分发挥群众的价格监督作用。"⟩
     methods := [.literal]
     conclusion := "政府价格主管部门负有充分发挥群众的价格监督作用的义务；群众价格监督的实际开展情况未定时，该义务本身仍由主体资格触发。"
     scopeNote := "只核第37条第1款第二句政府价格主管部门充分发挥群众价格监督作用的义务；主体是否为政府价格主管部门与群众价格监督是否实际开展逐项独立入参，后者未定或否定不消灭该义务，充分发挥的具体措施不在本结论内。"
     externalFacts := ["是否为政府价格主管部门", "群众价格监督是否实际开展"] },
   fun isGovernmentPriceDepartment publicPriceSupervisionUnderway => ⟨isGovernmentPriceDepartment, (isGovernmentPriceDepartment.and publicPriceSupervisionUnderway)⟩⟩

theorem article37DepartmentDuty_established :
    (article37DepartmentDuty.expected .established .established).firstTrigger = .established ∧
      (article37DepartmentDuty.expected .established .established).secondTrigger = .established := by
  decide

theorem article37DepartmentDuty_gates :
    (article37DepartmentDuty.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article37DepartmentDuty.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article37DepartmentDuty.expected .negated .negated).firstTrigger = .negated ∧
      (article37DepartmentDuty.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article37DepartmentDuty_characterization (isGovernmentPriceDepartment : FactStatus) (publicPriceSupervisionUnderway : FactStatus) :
    ((article37DepartmentDuty.expected isGovernmentPriceDepartment publicPriceSupervisionUnderway).firstTrigger = .established ↔
        isGovernmentPriceDepartment = .established) ∧
      ((article37DepartmentDuty.expected isGovernmentPriceDepartment publicPriceSupervisionUnderway).secondTrigger = .established ↔
        (isGovernmentPriceDepartment = .established ∧ publicPriceSupervisionUnderway = .established)) := by
  simp [article37DepartmentDuty, factStatus_and_established_iff]

@[legal_model] def article38DepartmentDuty :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 38, "2"⟩, "政府价格主管部门应当对举报者给予鼓励，并负责为举报者保密。"⟩
     methods := [.literal]
     conclusion := "政府价格主管部门对举报者负有给予鼓励的义务，并负有负责为举报者保密的义务；两项义务均以存在举报者为前提。"
     scopeNote := "只核第38条第2款第二句对举报者给予鼓励（第一项结论）与负责为举报者保密（第二项结论）；主体是否为政府价格主管部门与是否存在举报者逐项独立入参，鼓励的具体形式与保密的具体措施不在本结论内。"
     externalFacts := ["是否为政府价格主管部门", "是否存在举报者"] },
   fun isGovernmentPriceDepartment reporterExists => ⟨(isGovernmentPriceDepartment.and reporterExists), (isGovernmentPriceDepartment.and reporterExists)⟩⟩

theorem article38DepartmentDuty_established :
    (article38DepartmentDuty.expected .established .established).firstTrigger = .established ∧
      (article38DepartmentDuty.expected .established .established).secondTrigger = .established := by
  decide

theorem article38DepartmentDuty_gates :
    (article38DepartmentDuty.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article38DepartmentDuty.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article38DepartmentDuty.expected .negated .negated).firstTrigger = .negated ∧
      (article38DepartmentDuty.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article38DepartmentDuty_characterization (isGovernmentPriceDepartment : FactStatus) (reporterExists : FactStatus) :
    ((article38DepartmentDuty.expected isGovernmentPriceDepartment reporterExists).firstTrigger = .established ↔
        (isGovernmentPriceDepartment = .established ∧ reporterExists = .established)) ∧
      ((article38DepartmentDuty.expected isGovernmentPriceDepartment reporterExists).secondTrigger = .established ↔
        (isGovernmentPriceDepartment = .established ∧ reporterExists = .established)) := by
  simp [article38DepartmentDuty, factStatus_and_established_iff]

@[legal_model] def article46 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 46, "1"⟩, "价格工作人员泄露国家秘密、商业秘密以及滥用职权、徇私舞弊、玩忽职守、索贿受贿，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分。"⟩
     methods := [.literal]
     conclusion := "价格工作人员泄露国家秘密、商业秘密或者滥用职权、徇私舞弊、玩忽职守、索贿受贿，构成犯罪时触发依法追究刑事责任，尚不构成犯罪时触发依法给予处分；构成犯罪未定时两项均保留未定，两项不能同时确立。"
     scopeNote := "只核第46条依法追究刑事责任（第一项结论）与依法给予处分（第二项结论）；主体是否为价格工作人员、泄露国家秘密、泄露商业秘密、滥用职权、徇私舞弊、玩忽职守、索贿受贿与是否构成犯罪逐项独立入参，尚不构成犯罪由构成犯罪的否定编码、未定不塌陷为否定，罪名、刑罚与处分种类不在本结论内。"
     externalFacts := ["是否为价格工作人员", "是否泄露国家秘密", "是否泄露商业秘密", "是否滥用职权", "是否徇私舞弊", "是否玩忽职守", "是否索贿受贿", "是否构成犯罪"] },
   fun isPriceStaff leakedStateSecret leakedTradeSecret abusedPower practisedFavouritism neglectedDuty solicitedOrAcceptedBribes constitutesCrime => ⟨((isPriceStaff.and (((leakedStateSecret.or leakedTradeSecret).or (abusedPower.or practisedFavouritism)).or (neglectedDuty.or solicitedOrAcceptedBribes))).and constitutesCrime), ((isPriceStaff.and (((leakedStateSecret.or leakedTradeSecret).or (abusedPower.or practisedFavouritism)).or (neglectedDuty.or solicitedOrAcceptedBribes))).and constitutesCrime.not)⟩⟩

theorem article46_established :
    (article46.expected .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article46.expected .established .established .established .established .established .established .established .established).secondTrigger = .negated ∧
      (article46.expected .established .established .established .established .established .established .established .negated).secondTrigger = .established := by
  decide

theorem article46_gates :
    (article46.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article46.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article46.expected .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article46.expected .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article46_characterization (isPriceStaff : FactStatus) (leakedStateSecret : FactStatus) (leakedTradeSecret : FactStatus) (abusedPower : FactStatus) (practisedFavouritism : FactStatus) (neglectedDuty : FactStatus) (solicitedOrAcceptedBribes : FactStatus) (constitutesCrime : FactStatus) :
    ((article46.expected isPriceStaff leakedStateSecret leakedTradeSecret abusedPower practisedFavouritism neglectedDuty solicitedOrAcceptedBribes constitutesCrime).firstTrigger = .established ↔
        ((isPriceStaff = .established ∧ (((leakedStateSecret = .established ∨ leakedTradeSecret = .established) ∨ (abusedPower = .established ∨ practisedFavouritism = .established)) ∨ (neglectedDuty = .established ∨ solicitedOrAcceptedBribes = .established))) ∧ constitutesCrime = .established)) ∧
      ((article46.expected isPriceStaff leakedStateSecret leakedTradeSecret abusedPower practisedFavouritism neglectedDuty solicitedOrAcceptedBribes constitutesCrime).secondTrigger = .established ↔
        ((isPriceStaff = .established ∧ (((leakedStateSecret = .established ∨ leakedTradeSecret = .established) ∨ (abusedPower = .established ∨ practisedFavouritism = .established)) ∨ (neglectedDuty = .established ∨ solicitedOrAcceptedBribes = .established))) ∧ constitutesCrime = .negated)) := by
  simp [article46, factStatus_or_established_iff, factStatus_and_established_iff, factStatus_not_established_iff]

@[legal_model] def article42Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1998-05-01", 42, "1"⟩, "可以并处五千元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款为正数且不超过五千元时，幅度合规确立；恰为五千元在内。"
     scopeNote := "只核第42条可以并处五千元以下罚款的上限；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，拟定罚款为零时不编码为合规罚款，是否实际并处罚款不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then .undetermined
     else if 0 < fineCents ∧ fineCents ≤ 500000
         then .established else .negated⟩

theorem article42Fine_established :
    article42Fine.expected 500000 = .established ∧
      article42Fine.expected 1 = .established := by
  decide

theorem article42Fine_gates :
    article42Fine.expected 500001 = .negated ∧
      article42Fine.expected 0 = .negated ∧
      article42Fine.expected (-1) = .undetermined := by
  decide

theorem article42Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    article42Fine.expected fineCents = .established ↔
      0 < fineCents ∧ fineCents ≤ 500000 := by
  have h : ¬ fineCents < 0 := by omega
  by_cases hc : 0 < fineCents ∧ fineCents ≤ 500000 <;>
    simp [article42Fine, h, hc]

end CnLaw.Semantics.Economic.Price.SupervisionAndRemainingPenalties
