import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国台湾同胞投资保护法》第3条、第8条、第9条、第11条、第12条、第13条 · 投资权益保护、经营自主权与争议解决路径

1994-03-05 第八届全国人民代表大会常务委员会第六次会议通过；2016-09-03
第一次修正；2019-12-28 第十三届全国人民代表大会常务委员会第十五次会议
《关于修改〈中华人民共和国台湾同胞投资保护法〉的决定》第二次修正，
2020-01-01 施行，全法 14 条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S018，施行日期标注 2020-01-01）与中国人大网
现行全文，六处条款逐字一致。版本条号陷阱：2016 年第一次修正版为 16 条，
争议解决在第15条、优惠待遇在第13条；2019 年第二次修正后为现行 14 条，
争议解决在第13条、优惠待遇在第12条，本专题一律锁定现行 14 条版条号。

本专题核六处：第3条国家依法保护投资、投资收益和其他合法权益与投资必须
遵守国家法律法规两项义务分列；第8条台湾同胞投资企业依法经营管理时经营
自主权不受干涉；第9条企业集中地区可以依法成立台胞投资企业协会及其合法
权益受保护；第11条可以委托亲友作为投资代理人；第12条依照国务院有关
规定享受优惠待遇；第13条法定主体之间与投资有关争议的协商、调解、仲裁与
诉讼四条路径及其必要条件。已登记或在审的第2条第二款、第4条、第5条、
第6条、第10条不重证（见 data/semantic_coverage 既有分片与在审专题）。

事实未定时按强克莱尼三值语义传播：negated 主导 and、established 主导 or，
未定只在可能影响结果时使结果未定。条文只对特定主体、特定对象或者特定
争议给出结论的，适用前提不成立或者未核定时返回未定（本条不适用），不编码
为结论否定，更不编码为「禁止」；「可以」为裁量性授权或者程序权利资格，
「应当」「必须」为羁束义务，分列建模；许可、合意、法定依据作必要条件，
fail-closed 防御性校验。术语按本法定作用域使用：「其他省、自治区和
直辖市」「台湾同胞投资企业」「仲裁机构」均不跨法抽象，不特指任何具体
仲裁机构或者准据法。
-/

namespace CnLaw.Semantics.Economic.CrossStraitInvestment.DisputeResolutionAndRights
open CnLaw CnLaw.Organization

/-- 第3条第一款：国家依法保护台湾同胞投资者的投资、投资收益和其他合法
权益，系国家一侧的羁束义务；「其他合法权益」为开放列举，不作封闭枚举。
第二款：台湾同胞投资必须遵守国家的法律、法规，系投资者一侧的羁束义务，
其状态随外部核定的守法事实，不把义务不成立编码为「禁止投资」。 -/
@[legal_model] structure RightsProtectionResult where
  stateProtection : FactStatus
  complianceDuty : FactStatus

@[legal_model] def rightsProtection :
    LegalModel (FactStatus → FactStatus → RightsProtectionResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_018", "2020-01-01", 3, "1"⟩,
        "国家依法保护台湾同胞投资者的投资、投资收益和其他合法权益。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_018", "2020-01-01", 3, "2"⟩,
       "台湾同胞投资必须遵守国家的法律、法规。"⟩,
       .relatedProvision, "同条第二款规定投资者守法义务，与国家依法保护义务分列。"⟩]
     conclusion := "国家依法保护台湾同胞投资者的投资、投资收益和其他合法权益，系国家一侧羁束义务；台湾同胞投资必须遵守国家的法律、法规，系投资者一侧羁束义务。"
     scopeNote := "只核第3条两款；「其他合法权益」「依法」为开放表述，具体权益范围与保护程序依其他法律、行政法规判断；是否属本法所称台湾同胞投资依第2条第二款另核，本模型以作用域入参表示，不重证。"
     externalFacts := ["是否属本法所称台湾同胞投资", "投资是否遵守国家的法律、法规", "具体合法权益的范围"] },
   fun investmentInScope compliance =>
     match investmentInScope with
     | .established => ⟨.established, compliance⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem rightsProtection_state_duty (b : FactStatus) :
    (rightsProtection.expected .established b).stateProtection = .established ∧
      (rightsProtection.expected .established b).complianceDuty = b := by
  cases b <;> decide

theorem rightsProtection_compliance_iff (a b : FactStatus) :
    (rightsProtection.expected a b).complianceDuty = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem rightsProtection_compliance_negated :
    (rightsProtection.expected .established .negated).complianceDuty = .negated ∧
      (rightsProtection.expected .established .negated).stateProtection = .established := by
  exact ⟨rfl, rfl⟩

theorem rightsProtection_outside_scope (b : FactStatus) :
    (rightsProtection.expected .negated b).stateProtection = .undetermined ∧
      (rightsProtection.expected .undetermined b).complianceDuty = .undetermined := by
  cases b <;> decide

/-- 第8条：台湾同胞投资企业依法进行经营管理活动时，其经营管理的自主权
不受干涉。「依法进行经营管理活动」是保护前提，前提不成立或者未核定时本条
不适用、返回未定，不编码为「可以干涉」。 -/
@[legal_model] structure ManagementAutonomyResult where
  lawfulOperation : FactStatus
  autonomyProtected : FactStatus

@[legal_model] def managementAutonomy :
    LegalModel (FactStatus → FactStatus → ManagementAutonomyResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_018", "2020-01-01", 8, "1"⟩,
        "台湾同胞投资企业依法进行经营管理活动，其经营管理的自主权不受干涉。"⟩
     methods := [.literal]
     conclusion := "台湾同胞投资企业依法进行经营管理活动时，其经营管理自主权不受干涉。"
     scopeNote := "只核第8条经营自主权不受干涉；「依法进行经营管理活动」为保护前提，前提不成立或未核定时本条不适用、返回未定，不编码为「可以干涉」；自主权具体边界与救济依其他法律判断。"
     externalFacts := ["是否属于台湾同胞投资企业", "是否依法进行经营管理活动"] },
   fun enterpriseInScope operatesLawfully =>
     match enterpriseInScope with
     | .established => ⟨operatesLawfully,
         match operatesLawfully with
         | .established => .established
         | _ => .undetermined⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem managementAutonomy_protected_iff (a b : FactStatus) :
    (managementAutonomy.expected a b).autonomyProtected = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem managementAutonomy_nonlawful_undetermined :
    (managementAutonomy.expected .established .negated).autonomyProtected = .undetermined ∧
      (managementAutonomy.expected .established .undetermined).autonomyProtected = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem managementAutonomy_outside_scope (b : FactStatus) :
    (managementAutonomy.expected .negated b).autonomyProtected = .undetermined ∧
      (managementAutonomy.expected .undetermined b).lawfulOperation = .undetermined := by
  cases b <;> decide

/-- 第9条：在台湾同胞投资企业集中的地区，可以依法成立台湾同胞投资企业
协会，系裁量性授权；协会合法权益受法律保护，其状态随协会成立并享有合法
权益这一外部事实。非集中地区本条不适用、返回未定，不编码为「禁止成立」。 -/
@[legal_model] structure AssociationResult where
  formationPermitted : FactStatus
  rightsProtected : FactStatus

@[legal_model] def associationFormation :
    LegalModel (FactStatus → FactStatus → FactStatus → AssociationResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_018", "2020-01-01", 9, "1"⟩,
        "在台湾同胞投资企业集中的地区，可以依法成立台湾同胞投资企业协会，其合法权益受法律保护。"⟩
     methods := [.literal]
     conclusion := "在台湾同胞投资企业集中的地区可以依法成立台湾同胞投资企业协会，系裁量性授权；协会合法权益受法律保护。"
     scopeNote := "只核第9条协会成立的裁量授权与权益保护；「企业集中的地区」「依法」的认定与成立程序依其他规定，为外部事实；非集中地区本条不适用、返回未定，不编码为「禁止成立」。"
     externalFacts := ["是否属台湾同胞投资企业集中的地区", "是否依法成立", "协会是否已成立并享有合法权益"] },
   fun concentratedRegion lawfulFormation rightsExist =>
     match concentratedRegion with
     | .established => ⟨lawfulFormation, rightsExist⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem associationFormation_permitted_iff (b c : FactStatus) :
    (associationFormation.expected .established b c).formationPermitted = .established ↔
      b = .established := by
  cases b <;> cases c <;> decide

theorem associationFormation_rights_iff (a b c : FactStatus) :
    (associationFormation.expected a b c).rightsProtected = .established ↔
      a = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem associationFormation_outside_scope (b c : FactStatus) :
    (associationFormation.expected .negated b c).formationPermitted = .undetermined ∧
      (associationFormation.expected .undetermined b c).rightsProtected = .undetermined := by
  cases b <;> cases c <;> decide

/-- 第11条：台湾同胞投资者可以委托亲友作为其投资的代理人，系裁量性授权。
「亲友」限定代理人范围，拟委托代理人非亲友或者未核定时本条不适用、返回
未定，不编码为「禁止委托」。 -/
@[legal_model] structure AgentAppointmentResult where
  appointmentPermitted : FactStatus

@[legal_model] def agentAppointment :
    LegalModel (FactStatus → FactStatus → AgentAppointmentResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_018", "2020-01-01", 11, "1"⟩,
        "台湾同胞投资者可以委托亲友作为其投资的代理人。"⟩
     methods := [.literal]
     conclusion := "台湾同胞投资者可以委托亲友作为其投资的代理人，系裁量性授权。"
     scopeNote := "只核第11条委托亲友代理的裁量授权；委托非亲友时本条不适用、返回未定，不编码为「禁止委托」；代理权限、委托形式与效力依民法典等规定另核。"
     externalFacts := ["委托人是否为台湾同胞投资者", "拟委托代理人是否为亲友"] },
   fun investorInScope relativeOrFriend =>
     match investorInScope with
     | .established => ⟨relativeOrFriend⟩
     | _ => ⟨.undetermined⟩⟩

theorem agentAppointment_permitted_iff (a b : FactStatus) :
    (agentAppointment.expected a b).appointmentPermitted = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem agentAppointment_permits_only_relative :
    (agentAppointment.expected .established .negated).appointmentPermitted = .negated ∧
      (agentAppointment.expected .established .undetermined).appointmentPermitted = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem agentAppointment_outside_scope (b : FactStatus) :
    (agentAppointment.expected .negated b).appointmentPermitted = .undetermined ∧
      (agentAppointment.expected .undetermined b).appointmentPermitted = .undetermined := by
  cases b <;> decide

/-- 第12条：台湾同胞投资企业依照国务院关于鼓励台湾同胞投资的有关规定，
享受优惠待遇。「依照国务院……有关规定」是享受优惠的必要条件，未核定或者
不成立时返回未定或否定，不推定优惠待遇成立（fail-closed）。 -/
@[legal_model] structure PreferentialTreatmentResult where
  treatmentEntitlement : FactStatus

@[legal_model] def preferentialTreatment :
    LegalModel (FactStatus → FactStatus → PreferentialTreatmentResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_018", "2020-01-01", 12, "1"⟩,
        "台湾同胞投资企业依照国务院关于鼓励台湾同胞投资的有关规定，享受优惠待遇。"⟩
     methods := [.literal]
     conclusion := "台湾同胞投资企业依照国务院关于鼓励台湾同胞投资的有关规定享受优惠待遇，国务院有关规定是享受优惠的必要条件。"
     scopeNote := "只核第12条优惠待遇的规范依据；「依照国务院……有关规定」为必要条件，未核定或不成立时返回未定或否定，不推定优惠待遇成立（fail-closed）；优惠的具体种类、标准与程序不在本模型内。"
     externalFacts := ["是否属于台湾同胞投资企业", "是否符合国务院关于鼓励台湾同胞投资的有关规定"] },
   fun enterpriseInScope meetsStateCouncilRules =>
     match enterpriseInScope with
     | .established => ⟨meetsStateCouncilRules⟩
     | _ => ⟨.undetermined⟩⟩

theorem preferentialTreatment_entitlement_iff (a b : FactStatus) :
    (preferentialTreatment.expected a b).treatmentEntitlement = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem preferentialTreatment_fail_closed :
    (preferentialTreatment.expected .established .undetermined).treatmentEntitlement = .undetermined ∧
      (preferentialTreatment.expected .established .negated).treatmentEntitlement = .negated := by
  exact ⟨rfl, rfl⟩

theorem preferentialTreatment_outside_scope (b : FactStatus) :
    (preferentialTreatment.expected .negated b).treatmentEntitlement = .undetermined ∧
      (preferentialTreatment.expected .undetermined b).treatmentEntitlement = .undetermined := by
  cases b <;> decide

/-- 第13条第一款的适用前提：争议须发生于台湾同胞投资者与其他省、自治区
和直辖市的公司、企业、其他经济组织或者个人之间，且须「与投资有关」。
主体双方为合取必要条件，争议关联性单列为外部事实；前提未定时返回未定。
「其他省、自治区和直辖市」不含台湾、港澳与境外，该作用域依第2条第二款
另核，本模型不重证。 -/
@[legal_model] structure DisputeScopeResult where
  statutoryParties : FactStatus
  investmentRelated : FactStatus

@[legal_model] def disputeScope :
    LegalModel (FactStatus → FactStatus → FactStatus → DisputeScopeResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_018", "2020-01-01", 13, "1"⟩,
        "台湾同胞投资者与其他省、自治区和直辖市的公司、企业、其他经济组织或者个人之间发生的与投资有关的争议，当事人可以通过协商或者调解解决。"⟩
     methods := [.literal]
     conclusion := "第13条适用于台湾同胞投资者与其他省、自治区和直辖市的公司、企业、其他经济组织或者个人之间发生的与投资有关的争议；主体双方与争议关联性是并列的适用前提。"
     scopeNote := "只核第13条第一款的主体范围与「与投资有关」前提；「其他省、自治区和直辖市」不含台湾、港澳与境外，该作用域依第2条第二款另核，本模型不重证；争议是否「与投资有关」为外部事实，前提未定时返回未定。"
     externalFacts := ["争议一方是否为台湾同胞投资者", "争议另一方是否为其他省、自治区和直辖市的公司、企业、其他经济组织或者个人", "争议是否与投资有关"] },
   fun taiwanInvestor mainlandCounterparty investmentRelated =>
     ⟨taiwanInvestor.and mainlandCounterparty, investmentRelated⟩⟩

theorem disputeScope_parties_iff (a b c : FactStatus) :
    (disputeScope.expected a b c).statutoryParties = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem disputeScope_investment_related (a b c : FactStatus) :
    (disputeScope.expected a b c).investmentRelated = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem disputeScope_undetermined_party (c : FactStatus) :
    (disputeScope.expected .undetermined .established c).statutoryParties = .undetermined ∧
      (disputeScope.expected .negated .established c).statutoryParties = .negated ∧
        (disputeScope.expected .established .undetermined c).statutoryParties = .undetermined := by
  cases c <;> decide

/-- 第13条第一款：当事人可以通过协商或者调解解决。协商与调解是两条并列
的裁量性程序路径，「或者」不设先后顺位，任一条路径的状态不抵消另一条；
不以先协商或者先调解为提起其他程序的前提。争议适用性前提不成立时返回
未定。 -/
@[legal_model] structure ConsultationMediationResult where
  consultationPermitted : FactStatus
  mediationPermitted : FactStatus

@[legal_model] def consultationMediation :
    LegalModel (FactStatus → FactStatus → FactStatus → ConsultationMediationResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_018", "2020-01-01", 13, "1"⟩,
        "台湾同胞投资者与其他省、自治区和直辖市的公司、企业、其他经济组织或者个人之间发生的与投资有关的争议，当事人可以通过协商或者调解解决。"⟩
     methods := [.literal]
     conclusion := "在法定主体之间发生与投资有关的争议时，当事人可以通过协商或者调解解决；协商与调解是两条并列的裁量性程序路径，「或者」不设先后顺位。"
     scopeNote := "只核第13条第一款协商、调解两条程序路径；不以先协商或者先调解为提起其他程序的前提；争议主体或关联性前提不成立时本款不适用、返回未定；协商、调解的具体程序与效力依其他规定。"
     externalFacts := ["争议是否属第13条法定主体之间与投资有关的争议", "当事人是否选择协商", "当事人是否选择调解"] },
   fun disputeInScope chooseConsultation chooseMediation =>
     match disputeInScope with
     | .established => ⟨chooseConsultation, chooseMediation⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem consultationMediation_paths_independent (a b c : FactStatus) :
    (consultationMediation.expected a b c).consultationPermitted =
      (match a with | .established => b | _ => .undetermined) ∧
    (consultationMediation.expected a b c).mediationPermitted =
      (match a with | .established => c | _ => .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

theorem consultationMediation_or_iff (a b c : FactStatus) :
    ((consultationMediation.expected a b c).consultationPermitted.or
      (consultationMediation.expected a b c).mediationPermitted) = .established ↔
      a = .established ∧ (b = .established ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem consultationMediation_outside_scope (b c : FactStatus) :
    (consultationMediation.expected .negated b c).consultationPermitted = .undetermined ∧
      (consultationMediation.expected .undetermined b c).mediationPermitted = .undetermined := by
  cases b <;> cases c <;> decide

/-- 第13条第二款：当事人不愿协商、调解的，或者经协商、调解不成的，可以
依据合同中的仲裁条款或者事后达成的书面仲裁协议，提交仲裁机构仲裁。前置
情景与仲裁合意为两项并列必要条件；仲裁条款与书面协议为择一析取，任一
确立即可。要件未核定时按 fail-closed 返回未定，不编码为「禁止仲裁」。 -/
@[legal_model] structure ArbitrationPathResult where
  arbitrationPermitted : FactStatus

@[legal_model] def arbitrationPath :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ArbitrationPathResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_018", "2020-01-01", 13, "2"⟩,
        "当事人不愿协商、调解的，或者经协商、调解不成的，可以依据合同中的仲裁条款或者事后达成的书面仲裁协议，提交仲裁机构仲裁。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_018", "2020-01-01", 13, "1"⟩,
       "台湾同胞投资者与其他省、自治区和直辖市的公司、企业、其他经济组织或者个人之间发生的与投资有关的争议，当事人可以通过协商或者调解解决。"⟩,
       .relatedProvision, "同条第一款提供协商、调解情景，本款「不愿协商、调解」与「经协商、调解不成」沿用该情景，不另设独立的协商义务。"⟩]
     conclusion := "当事人不愿协商、调解或者经协商、调解不成的，可以依据合同中的仲裁条款或者事后达成的书面仲裁协议提交仲裁机构仲裁；前置情景与仲裁合意是两项并列必要条件。"
     scopeNote := "只核第13条第二款仲裁路径的授权要件；合同中的仲裁条款与事后书面仲裁协议为择一析取，任一确立即可；要件未核定时按 fail-closed 返回未定，不编码为「禁止仲裁」；仲裁机构的具体选定、仲裁协议效力与裁决承认执行依仲裁法及相关规定另核，不因本款授权推定仲裁协议必然有效或排除法院管辖。"
     externalFacts := ["争议是否属第13条法定主体之间与投资有关的争议", "当事人是否不愿协商、调解或者经协商、调解不成", "合同中是否订立仲裁条款", "事后是否达成书面仲裁协议", "仲裁协议是否有效"] },
   fun disputeInScope noConsultationOrFailed arbitrationClause writtenAgreement =>
     match disputeInScope with
     | .established => ⟨noConsultationOrFailed.and (arbitrationClause.or writtenAgreement)⟩
     | _ => ⟨.undetermined⟩⟩

theorem arbitrationPath_established_iff (a b c d : FactStatus) :
    (arbitrationPath.expected a b c d).arbitrationPermitted = .established ↔
      a = .established ∧ b = .established ∧ (c = .established ∨ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem arbitrationPath_clause_or_agreement (a : FactStatus) :
    (arbitrationPath.expected .established .established .established .negated).arbitrationPermitted = .established ∧
      (arbitrationPath.expected .established .established .negated .established).arbitrationPermitted = .established ∧
        (arbitrationPath.expected a .established .established .established).arbitrationPermitted =
          (match a with | .established => .established | _ => .undetermined) := by
  cases a <;> decide

theorem arbitrationPath_fail_closed (b : FactStatus) :
    (arbitrationPath.expected .established .established .undetermined .undetermined).arbitrationPermitted = .undetermined ∧
      (arbitrationPath.expected .established .undetermined .established b).arbitrationPermitted = .undetermined := by
  cases b <;> decide

theorem arbitrationPath_outside_scope (b c d : FactStatus) :
    (arbitrationPath.expected .negated b c d).arbitrationPermitted = .undetermined ∧
      (arbitrationPath.expected .undetermined b c d).arbitrationPermitted = .undetermined := by
  cases b <;> cases c <;> cases d <;> decide

/-- 第13条第三款：当事人未在合同中订立仲裁条款，事后又未达成书面仲裁
协议的，可以向人民法院提起诉讼。两个否定事实是诉讼路径的合取必要条件；
要件未核定时按 fail-closed 返回未定，不推定可诉。返回 negated 仅表示本款
授权要件不成立，不等于认定人民法院无管辖权，也不等于认定仲裁协议有效。 -/
@[legal_model] structure LitigationPathResult where
  litigationPermitted : FactStatus

@[legal_model] def litigationPath :
    LegalModel (FactStatus → FactStatus → FactStatus → LitigationPathResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_018", "2020-01-01", 13, "3"⟩,
        "当事人未在合同中订立仲裁条款，事后又未达成书面仲裁协议的，可以向人民法院提起诉讼。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_05_018", "2020-01-01", 13, "2"⟩,
       "当事人不愿协商、调解的，或者经协商、调解不成的，可以依据合同中的仲裁条款或者事后达成的书面仲裁协议，提交仲裁机构仲裁。"⟩,
       .relatedProvision, "同条第二款以仲裁条款或者书面仲裁协议为仲裁路径要件，本款以二者均无作为诉讼路径要件，两款并列不互相抵消。"⟩]
     conclusion := "当事人未在合同中订立仲裁条款且事后又未达成书面仲裁协议的，可以向人民法院提起诉讼；两个否定事实是诉讼路径的合取必要条件。"
     scopeNote := "只核第13条第三款诉讼路径的授权要件；要件未核定时按 fail-closed 返回未定，不推定可诉；返回否定仅表示本款授权要件不成立，不等于认定人民法院无管辖权，也不等于认定仲裁协议有效或排除法院管辖，该类判断依仲裁法、民诉法另核。"
     externalFacts := ["争议是否属第13条法定主体之间与投资有关的争议", "合同中是否未订立仲裁条款", "事后是否未达成书面仲裁协议", "人民法院管辖与受理条件"] },
   fun disputeInScope noArbitrationClause noWrittenAgreement =>
     match disputeInScope with
     | .established => ⟨noArbitrationClause.and noWrittenAgreement⟩
     | _ => ⟨.undetermined⟩⟩

theorem litigationPath_established_iff (a b c : FactStatus) :
    (litigationPath.expected a b c).litigationPermitted = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem litigationPath_clause_blocks_limitation (b : FactStatus) :
    (litigationPath.expected .established .negated b).litigationPermitted = .negated ∧
      (litigationPath.expected .established b .negated).litigationPermitted = .negated := by
  cases b <;> decide

theorem litigationPath_fail_closed (b : FactStatus) :
    (litigationPath.expected .established .undetermined .established).litigationPermitted = .undetermined ∧
      (litigationPath.expected .established .established .undetermined).litigationPermitted = .undetermined ∧
        (litigationPath.expected b .established .established).litigationPermitted =
          (match b with | .established => .established | _ => .undetermined) := by
  cases b <;> decide

theorem litigationPath_outside_scope (b c : FactStatus) :
    (litigationPath.expected .negated b c).litigationPermitted = .undetermined ∧
      (litigationPath.expected .undetermined b c).litigationPermitted = .undetermined := by
  cases b <;> cases c <;> decide

/-- 两款并列不互相抵消：第二款授权成立不改写第三款的合取要件，第三款
要件未核定时仍保持未定，不由第二款的授权推定法院管辖被排除。 -/
theorem arbitration_and_litigation_not_offset :
    (arbitrationPath.expected .established .established .established .negated).arbitrationPermitted = .established ∧
      (litigationPath.expected .established .negated .negated).litigationPermitted = .negated ∧
        (litigationPath.expected .established .undetermined .undetermined).litigationPermitted = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Economic.CrossStraitInvestment.DisputeResolutionAndRights
