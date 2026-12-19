import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《农业技术推广法》推广前置要件、自愿原则、服务性质与违法责任边界

本文件逐条核对 2024-04-26 修正的《中华人民共和国农业技术推广法》第21、22、24、28、34、35、36、37、38条。

- 第21条：推广的农业技术必须在推广地区经过试验证明具有先进性、适用性和安全性；
- 第22条第3款：农业劳动者和农业生产经营组织根据自愿的原则应用农业技术，任何单位或者个人不得强迫；
- 第24条第1款：各级国家农业技术推广机构履行公益性职责推广农业技术，实行无偿服务；
- 第24条第2款：国家农业技术推广机构以外的单位及科技人员可以有偿提供农业技术，应当订立合同；
- 第28条第4款：任何单位或者个人不得截留或者挪用用于农业技术推广的资金；
- 第34条：各级人民政府有关部门及其工作人员未依照本法规定履行职责的处分；
- 第35条：国家农业技术推广机构及其工作人员未依照本法规定履行职责的责令限期改正、通报批评与处分；
- 第36条：推广未经试验证明具有先进性、适用性或者安全性的农业技术造成损失的赔偿责任；
- 第37条：强迫农业劳动者、农业生产经营组织应用农业技术造成损失的赔偿责任；
- 第38条：截留或者挪用用于农业技术推广的资金的处分与刑事责任。

各模型以 `FactStatus` 三态表示事实要件（已确认、已否定、未定），用强 Kleene ∧/∨ 合成。
附条件要件（如“造成损失”“构成犯罪的”）为未定时，相应附随后果保持未定。
-/

namespace CnLaw.Semantics.Economic.AgriculturalExtension.Liability

open CnLaw CnLaw.Organization

/-! ## 第21条 推广的农业技术须经试验证明三性 -/

/-- 第21条推广前置要件：在推广地区经过试验证明具有先进性、适用性和安全性。 -/
@[legal_model] def promotionQualification :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_014", "2024-04-26", 21, "1"⟩,
       "向农业劳动者和农业生产经营组织推广的农业技术，必须在推广地区经过试验证明具有先进性、适用性和安全性。"⟩
     methods := [.literal]
     conclusion := "向农业劳动者和农业生产经营组织推广的农业技术，必须在推广地区经过试验证明具有先进性、适用性和安全性；试验、先进性、适用性、安全性四项要件全部成立方符合第21条的推广要求。"
     scopeNote := "只核第21条推广前置要件是否具备：试验、先进性、适用性、安全性须全部成立；不判断试验机构资质、试验方法与证明标准，也不涉及推广主体与推广行为本身。"
     externalFacts := [
       "推广的农业技术在推广地区经过试验的事实",
       "经试验证明具有先进性的事实",
       "经试验证明具有适用性的事实",
       "经试验证明具有安全性的事实"
     ] },
   fun tested advanced applicable safe =>
     ((tested.and advanced).and applicable).and safe⟩

theorem promotion_qualification_iff (tested advanced applicable safe : FactStatus) :
    promotionQualification.expected tested advanced applicable safe = .established ↔
      tested = .established ∧ advanced = .established ∧ applicable = .established ∧ safe = .established := by
  cases tested <;> cases advanced <;> cases applicable <;> cases safe <;> decide

theorem promotion_qualification_negated_iff (tested advanced applicable safe : FactStatus) :
    promotionQualification.expected tested advanced applicable safe = .negated ↔
      tested = .negated ∨ advanced = .negated ∨ applicable = .negated ∨ safe = .negated := by
  cases tested <;> cases advanced <;> cases applicable <;> cases safe <;> decide

theorem promotion_qualification_undetermined_iff (tested advanced applicable safe : FactStatus) :
    promotionQualification.expected tested advanced applicable safe = .undetermined ↔
      (tested ≠ .negated ∧ advanced ≠ .negated ∧ applicable ≠ .negated ∧ safe ≠ .negated) ∧
        (tested = .undetermined ∨ advanced = .undetermined ∨ applicable = .undetermined ∨ safe = .undetermined) := by
  cases tested <;> cases advanced <;> cases applicable <;> cases safe <;> decide

theorem promotion_qualification_boundaries :
    (promotionQualification.expected .established .established .established .established) = .established ∧
    (promotionQualification.expected .established .established .established .negated) = .negated ∧
    (promotionQualification.expected .established .negated .established .established) = .negated ∧
    (promotionQualification.expected .undetermined .established .established .established) = .undetermined := by
  decide

theorem promotion_qualification_unknown_boundaries :
    (promotionQualification.expected .undetermined .negated .established .established) = .negated ∧
    (promotionQualification.expected .established .undetermined .established .established) = .undetermined ∧
    (promotionQualification.expected .undetermined .established .negated .established) = .negated := by
  decide

/-! ## 第22条第3款 应用农业技术的自愿原则 -/

/-- 第22条第3款的合规结论：系自愿应用且不存在强迫。 -/
@[legal_model] structure VoluntaryApplication where
  /-- 符合自愿原则：农业劳动者和农业生产经营组织自愿应用农业技术，不存在强迫 -/
  compliant : FactStatus

@[legal_model] def voluntaryApplication :
    LegalModel (FactStatus → FactStatus → VoluntaryApplication) :=
  ⟨{ source := ⟨⟨.registered "cn_05_014", "2024-04-26", 22, "3"⟩,
       "农业劳动者和农业生产经营组织根据自愿的原则应用农业技术，任何单位或者个人不得强迫。"⟩
     methods := [.literal]
     conclusion := "农业劳动者和农业生产经营组织根据自愿的原则应用农业技术；应用系基于自愿且不存在任何单位或者个人强迫的，符合第22条第3款。"
     scopeNote := "只核第22条第3款自愿原则：自愿应用成立且不存在强迫才合规；强迫行为成立即否定合规。不判断“强迫”的手段与程度，也不涉及民事赔偿（另见第37条）。"
     externalFacts := [
       "农业劳动者或农业生产经营组织应用农业技术系基于自愿的事实",
       "任何单位或者个人强迫其应用农业技术的事实"
     ] },
   fun voluntary coercion =>
     { compliant := voluntary.and coercion.not }⟩

theorem voluntary_application_iff (voluntary coercion : FactStatus) :
    (voluntaryApplication.expected voluntary coercion).compliant = .established ↔
      voluntary = .established ∧ coercion = .negated := by
  cases voluntary <;> cases coercion <;> decide

theorem voluntary_application_negated_iff (voluntary coercion : FactStatus) :
    (voluntaryApplication.expected voluntary coercion).compliant = .negated ↔
      voluntary = .negated ∨ coercion = .established := by
  cases voluntary <;> cases coercion <;> decide

theorem voluntary_application_undetermined_iff (voluntary coercion : FactStatus) :
    (voluntaryApplication.expected voluntary coercion).compliant = .undetermined ↔
      (voluntary ≠ .negated ∧ coercion ≠ .established) ∧
        (voluntary = .undetermined ∨ coercion = .undetermined) := by
  cases voluntary <;> cases coercion <;> decide

theorem voluntary_application_boundaries :
    (voluntaryApplication.expected .established .negated).compliant = .established ∧
    (voluntaryApplication.expected .established .established).compliant = .negated ∧
    (voluntaryApplication.expected .negated .negated).compliant = .negated ∧
    (voluntaryApplication.expected .undetermined .negated).compliant = .undetermined := by
  decide

theorem voluntary_application_unknown_boundaries :
    (voluntaryApplication.expected .established .undetermined).compliant = .undetermined ∧
    (voluntaryApplication.expected .negated .established).compliant = .negated ∧
    (voluntaryApplication.expected .undetermined .established).compliant = .negated := by
  decide

/-! ## 第24条第1款 国家农业技术推广机构的无偿服务 -/

/-- 第24条第1款：各级国家农业技术推广机构履行公益性职责推广农业技术的无偿服务义务。 -/
@[legal_model] def publicFreeService :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_014", "2024-04-26", 24, "1"⟩,
       "各级国家农业技术推广机构应当认真履行本法第十一条规定的公益性职责，向农业劳动者和农业生产经营组织推广农业技术，实行无偿服务。"⟩
     methods := [.literal]
     conclusion := "各级国家农业技术推广机构履行公益性职责向农业劳动者和农业生产经营组织推广农业技术的，触发第24条第1款的实行无偿服务义务；国家农业技术推广机构以外的单位及科技人员不适用本款。"
     scopeNote := "只核第24条第1款无偿服务义务的触发（主体为各级国家农业技术推广机构且从事公益性推广服务）；不判断收费的对价与形式，也不涉及第24条第2款有偿服务。"
     externalFacts := [
       "推广主体属于各级国家农业技术推广机构的事实",
       "向农业劳动者、农业生产经营组织推广农业技术的事实"
     ] },
   fun publicInstitution service =>
     publicInstitution.and service⟩

theorem public_free_service_iff (publicInstitution service : FactStatus) :
    publicFreeService.expected publicInstitution service = .established ↔
      publicInstitution = .established ∧ service = .established := by
  cases publicInstitution <;> cases service <;> decide

theorem public_free_service_negated_iff (publicInstitution service : FactStatus) :
    publicFreeService.expected publicInstitution service = .negated ↔
      publicInstitution = .negated ∨ service = .negated := by
  cases publicInstitution <;> cases service <;> decide

theorem public_free_service_undetermined_iff (publicInstitution service : FactStatus) :
    publicFreeService.expected publicInstitution service = .undetermined ↔
      (publicInstitution ≠ .negated ∧ service ≠ .negated) ∧
        (publicInstitution = .undetermined ∨ service = .undetermined) := by
  cases publicInstitution <;> cases service <;> decide

theorem public_free_service_boundaries :
    (publicFreeService.expected .established .established) = .established ∧
    (publicFreeService.expected .established .negated) = .negated ∧
    (publicFreeService.expected .negated .established) = .negated ∧
    (publicFreeService.expected .undetermined .established) = .undetermined := by
  decide

theorem public_free_service_unknown_boundaries :
    (publicFreeService.expected .established .undetermined) = .undetermined ∧
    (publicFreeService.expected .undetermined .negated) = .negated ∧
    (publicFreeService.expected .negated .undetermined) = .negated := by
  decide

/-! ## 第24条第2款 有偿服务许可与订立合同义务 -/

/-- 第24条第2款的两项后果：可以有偿服务、应当订立合同。 -/
@[legal_model] structure PaidExtensionService where
  /-- 国家农业技术推广机构以外的单位及科技人员可以有偿提供农业技术 -/
  paidServiceAvailable : FactStatus
  /-- 进行农业技术转让、服务、承包、咨询或者入股，当事人各方应当订立合同 -/
  contractRequired : FactStatus

@[legal_model] def paidExtension :
    LegalModel (FactStatus → FactStatus → PaidExtensionService) :=
  ⟨{ source := ⟨⟨.registered "cn_05_014", "2024-04-26", 24, "2"⟩,
       "国家农业技术推广机构以外的单位及科技人员以技术转让、技术服务、技术承包、技术咨询和技术入股等形式提供农业技术的，可以实行有偿服务，其合法收入和植物新品种、农业技术专利等知识产权受法律保护。进行农业技术转让、技术服务、技术承包、技术咨询和技术入股，当事人各方应当订立合同，约定各自的权利和义务。"⟩
     methods := [.literal]
     conclusion := "国家农业技术推广机构以外的单位及科技人员以技术转让、技术服务、技术承包、技术咨询或者技术入股等形式提供农业技术的，可以实行有偿服务，当事人各方应当订立合同约定各自权利义务。"
     scopeNote := "只核第24条第2款两项后果的触发：主体属于国家农业技术推广机构以外的单位或科技人员，且采取五种形式之一；不判断合同效力、合法收入与知识产权的具体范围。“可以实行有偿服务”是许可而非义务，也不等于禁止无偿。第二句“当事人各方应当订立合同”未重复写出主体，本模型按与第一句同一主体（国家农业技术推广机构以外的单位及科技人员）连续读取；该解释选择待法学复核。"
     externalFacts := [
       "提供农业技术的主体属于国家农业技术推广机构以外的单位或科技人员的事实",
       "以技术转让、技术服务、技术承包、技术咨询或者技术入股等形式提供农业技术的事实"
     ] },
   fun nonPublic form =>
     let conduct := nonPublic.and form
     { paidServiceAvailable := conduct
       contractRequired := conduct }⟩

theorem paid_extension_available_iff (nonPublic form : FactStatus) :
    (paidExtension.expected nonPublic form).paidServiceAvailable = .established ↔
      nonPublic = .established ∧ form = .established := by
  cases nonPublic <;> cases form <;> decide

theorem paid_extension_available_negated_iff (nonPublic form : FactStatus) :
    (paidExtension.expected nonPublic form).paidServiceAvailable = .negated ↔
      nonPublic = .negated ∨ form = .negated := by
  cases nonPublic <;> cases form <;> decide

theorem paid_extension_available_undetermined_iff (nonPublic form : FactStatus) :
    (paidExtension.expected nonPublic form).paidServiceAvailable = .undetermined ↔
      (nonPublic ≠ .negated ∧ form ≠ .negated) ∧
        (nonPublic = .undetermined ∨ form = .undetermined) := by
  cases nonPublic <;> cases form <;> decide

theorem paid_extension_contract_iff (nonPublic form : FactStatus) :
    (paidExtension.expected nonPublic form).contractRequired = .established ↔
      nonPublic = .established ∧ form = .established := by
  cases nonPublic <;> cases form <;> decide

theorem paid_extension_contract_negated_iff (nonPublic form : FactStatus) :
    (paidExtension.expected nonPublic form).contractRequired = .negated ↔
      nonPublic = .negated ∨ form = .negated := by
  cases nonPublic <;> cases form <;> decide

theorem paid_extension_contract_undetermined_iff (nonPublic form : FactStatus) :
    (paidExtension.expected nonPublic form).contractRequired = .undetermined ↔
      (nonPublic ≠ .negated ∧ form ≠ .negated) ∧
        (nonPublic = .undetermined ∨ form = .undetermined) := by
  cases nonPublic <;> cases form <;> decide

theorem paid_extension_boundaries :
    (paidExtension.expected .established .established).paidServiceAvailable = .established ∧
    (paidExtension.expected .established .negated).paidServiceAvailable = .negated ∧
    (paidExtension.expected .negated .established).contractRequired = .negated ∧
    (paidExtension.expected .established .undetermined).contractRequired = .undetermined := by
  decide

theorem paid_extension_unknown_boundaries :
    (paidExtension.expected .undetermined .established).paidServiceAvailable = .undetermined ∧
    (paidExtension.expected .undetermined .established).contractRequired = .undetermined ∧
    (paidExtension.expected .negated .negated).paidServiceAvailable = .negated := by
  decide

/-! ## 第28条第4款 不得截留或者挪用农业技术推广资金 -/

/-- 第28条第4款的违反结论：存在截留或者挪用农业技术推广资金的行为。 -/
@[legal_model] def extensionFundsProtection :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_014", "2024-04-26", 28, "4"⟩,
       "任何单位或者个人不得截留或者挪用用于农业技术推广的资金。"⟩
     methods := [.literal]
     conclusion := "任何单位或者个人截留或者挪用用于农业技术推广的资金的，即违反第28条第4款的禁止性规定；两项行为任一成立即构成违反。"
     scopeNote := "只核第28条第4款禁止性规定是否被违反（截留或者挪用），不判断资金是否属于财政资金、截留挪用的数额与期限；资金“用于农业技术推广”须作为外部事实认定。"
     externalFacts := [
       "截留用于农业技术推广的资金的事实",
       "挪用用于农业技术推广的资金的事实"
     ] },
   fun intercept divert =>
     intercept.or divert⟩

theorem extension_funds_protection_iff (intercept divert : FactStatus) :
    extensionFundsProtection.expected intercept divert = .established ↔
      intercept = .established ∨ divert = .established := by
  cases intercept <;> cases divert <;> decide

theorem extension_funds_protection_negated_iff (intercept divert : FactStatus) :
    extensionFundsProtection.expected intercept divert = .negated ↔
      intercept = .negated ∧ divert = .negated := by
  cases intercept <;> cases divert <;> decide

theorem extension_funds_protection_undetermined_iff (intercept divert : FactStatus) :
    extensionFundsProtection.expected intercept divert = .undetermined ↔
      (intercept ≠ .established ∧ divert ≠ .established) ∧
        (intercept = .undetermined ∨ divert = .undetermined) := by
  cases intercept <;> cases divert <;> decide

theorem extension_funds_protection_boundaries :
    (extensionFundsProtection.expected .established .negated) = .established ∧
    (extensionFundsProtection.expected .negated .established) = .established ∧
    (extensionFundsProtection.expected .negated .negated) = .negated ∧
    (extensionFundsProtection.expected .undetermined .negated) = .undetermined := by
  decide

theorem extension_funds_protection_unknown_boundaries :
    (extensionFundsProtection.expected .undetermined .established) = .established ∧
    (extensionFundsProtection.expected .established .undetermined) = .established ∧
    (extensionFundsProtection.expected .undetermined .undetermined) = .undetermined := by
  decide

/-! ## 第34条 各级人民政府有关部门及其工作人员未履行职责的处分 -/

/-- 第34条的后果：对直接负责的主管人员和其他直接责任人员依法给予处分。 -/
@[legal_model] structure DepartmentDutyLiability where
  /-- 对直接负责的主管人员和其他直接责任人员依法给予处分 -/
  discipline : FactStatus

@[legal_model] def departmentDutyLiability :
    LegalModel (FactStatus → DepartmentDutyLiability) :=
  ⟨{ source := ⟨⟨.registered "cn_05_014", "2024-04-26", 34, "1"⟩,
       "各级人民政府有关部门及其工作人员未依照本法规定履行职责的，对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal]
     conclusion := "各级人民政府有关部门及其工作人员未依照本法规定履行职责的，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第34条处分的触发（未依照本法规定履行职责），不判断处分种类、幅度以及“未履行职责”所违反的具体条文（须回到本法各条核对）。"
     externalFacts := [
       "各级人民政府有关部门或其工作人员未依照本法规定履行职责的事实"
     ] },
   fun failDuty =>
     { discipline := failDuty }⟩

theorem department_duty_discipline_iff (failDuty : FactStatus) :
    (departmentDutyLiability.expected failDuty).discipline = .established ↔
      failDuty = .established := by
  cases failDuty <;> decide

theorem department_duty_discipline_negated_iff (failDuty : FactStatus) :
    (departmentDutyLiability.expected failDuty).discipline = .negated ↔
      failDuty = .negated := by
  cases failDuty <;> decide

theorem department_duty_discipline_undetermined_iff (failDuty : FactStatus) :
    (departmentDutyLiability.expected failDuty).discipline = .undetermined ↔
      failDuty = .undetermined := by
  cases failDuty <;> decide

theorem department_duty_boundaries :
    (departmentDutyLiability.expected .established).discipline = .established ∧
    (departmentDutyLiability.expected .negated).discipline = .negated ∧
    (departmentDutyLiability.expected .undetermined).discipline = .undetermined := by
  decide

/-! ## 第35条 国家农业技术推广机构及其工作人员未履行职责的责任 -/

/-- 第35条的两项后果：责令限期改正、通报批评；处分。 -/
@[legal_model] structure InstitutionDutyLiability where
  /-- 由主管机关责令限期改正、通报批评 -/
  rectification : FactStatus
  /-- 对直接负责的主管人员和其他直接责任人员依法给予处分 -/
  discipline : FactStatus

@[legal_model] def institutionDutyLiability :
    LegalModel (FactStatus → InstitutionDutyLiability) :=
  ⟨{ source := ⟨⟨.registered "cn_05_014", "2024-04-26", 35, "1"⟩,
       "国家农业技术推广机构及其工作人员未依照本法规定履行职责的，由主管机关责令限期改正，通报批评；对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal]
     conclusion := "国家农业技术推广机构及其工作人员未依照本法规定履行职责的，由主管机关责令限期改正、通报批评；对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第35条责令改正通报批评与处分的触发（未依照本法规定履行职责），不判断主管机关、改正期限、处分种类与幅度。"
     externalFacts := [
       "国家农业技术推广机构或其工作人员未依照本法规定履行职责的事实"
     ] },
   fun failDuty =>
     { rectification := failDuty
       discipline := failDuty }⟩

theorem institution_duty_rectification_iff (failDuty : FactStatus) :
    (institutionDutyLiability.expected failDuty).rectification = .established ↔
      failDuty = .established := by
  cases failDuty <;> decide

theorem institution_duty_rectification_negated_iff (failDuty : FactStatus) :
    (institutionDutyLiability.expected failDuty).rectification = .negated ↔
      failDuty = .negated := by
  cases failDuty <;> decide

theorem institution_duty_rectification_undetermined_iff (failDuty : FactStatus) :
    (institutionDutyLiability.expected failDuty).rectification = .undetermined ↔
      failDuty = .undetermined := by
  cases failDuty <;> decide

theorem institution_duty_discipline_iff (failDuty : FactStatus) :
    (institutionDutyLiability.expected failDuty).discipline = .established ↔
      failDuty = .established := by
  cases failDuty <;> decide

theorem institution_duty_discipline_negated_iff (failDuty : FactStatus) :
    (institutionDutyLiability.expected failDuty).discipline = .negated ↔
      failDuty = .negated := by
  cases failDuty <;> decide

theorem institution_duty_discipline_undetermined_iff (failDuty : FactStatus) :
    (institutionDutyLiability.expected failDuty).discipline = .undetermined ↔
      failDuty = .undetermined := by
  cases failDuty <;> decide

theorem institution_duty_boundaries :
    (institutionDutyLiability.expected .established).rectification = .established ∧
    (institutionDutyLiability.expected .negated).rectification = .negated ∧
    (institutionDutyLiability.expected .undetermined).discipline = .undetermined ∧
    (institutionDutyLiability.expected .established).discipline = .established := by
  decide

/-! ## 第36条 推广未经试验证明三性的农业技术的赔偿责任 -/

/-- 第36条的后果：推广未经试验证明具有先进性、适用性或者安全性的农业技术造成损失的赔偿责任。 -/
@[legal_model] def untestedPromotionLiability :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_014", "2024-04-26", 36, "1"⟩,
       "违反本法规定，向农业劳动者、农业生产经营组织推广未经试验证明具有先进性、适用性或者安全性的农业技术，造成损失的，应当承担赔偿责任。"⟩
     methods := [.literal]
     conclusion := "向农业劳动者、农业生产经营组织推广未经试验证明具有先进性、适用性或者安全性的农业技术并造成损失的，应当承担赔偿责任。"
     scopeNote := "只核第36条赔偿责任的触发要件；“未经试验证明具有先进性、适用性或者安全性”整体作为外部事实认定（对应第21条试验证明要件的欠缺），不判断损失数额与因果关系程度。"
     externalFacts := [
       "向农业劳动者或农业生产经营组织推广的农业技术未经试验证明具有先进性、适用性或者安全性的事实",
       "造成损失的事实"
     ] },
   fun unproven loss =>
     unproven.and loss⟩

theorem untested_promotion_liability_iff (unproven loss : FactStatus) :
    untestedPromotionLiability.expected unproven loss = .established ↔
      unproven = .established ∧ loss = .established := by
  cases unproven <;> cases loss <;> decide

theorem untested_promotion_liability_negated_iff (unproven loss : FactStatus) :
    untestedPromotionLiability.expected unproven loss = .negated ↔
      unproven = .negated ∨ loss = .negated := by
  cases unproven <;> cases loss <;> decide

theorem untested_promotion_liability_undetermined_iff (unproven loss : FactStatus) :
    untestedPromotionLiability.expected unproven loss = .undetermined ↔
      (unproven ≠ .negated ∧ loss ≠ .negated) ∧
        (unproven = .undetermined ∨ loss = .undetermined) := by
  cases unproven <;> cases loss <;> decide

theorem untested_promotion_liability_requires_loss (unproven : FactStatus) :
    untestedPromotionLiability.expected unproven .negated = .negated := by
  cases unproven <;> decide

theorem untested_promotion_liability_boundaries :
    (untestedPromotionLiability.expected .established .established) = .established ∧
    (untestedPromotionLiability.expected .established .negated) = .negated ∧
    (untestedPromotionLiability.expected .negated .established) = .negated ∧
    (untestedPromotionLiability.expected .undetermined .established) = .undetermined := by
  decide

theorem untested_promotion_liability_unknown_boundaries :
    (untestedPromotionLiability.expected .established .undetermined) = .undetermined ∧
    (untestedPromotionLiability.expected .undetermined .negated) = .negated ∧
    (untestedPromotionLiability.expected .negated .undetermined) = .negated := by
  decide

/-! ## 第37条 强迫应用农业技术的赔偿责任 -/

/-- 第37条的后果：强迫农业劳动者、农业生产经营组织应用农业技术造成损失的赔偿责任。 -/
@[legal_model] def coercionLiability :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_014", "2024-04-26", 37, "1"⟩,
       "违反本法规定，强迫农业劳动者、农业生产经营组织应用农业技术，造成损失的，依法承担赔偿责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定强迫农业劳动者、农业生产经营组织应用农业技术并造成损失的，依法承担赔偿责任。"
     scopeNote := "只核第37条赔偿责任的触发要件（强迫行为与损失），不判断损失数额与因果关系程度；强迫行为同时违反第22条第3款。"
     externalFacts := [
       "强迫农业劳动者或农业生产经营组织应用农业技术的事实",
       "造成损失的事实"
     ] },
   fun coercion loss =>
     coercion.and loss⟩

theorem coercion_liability_iff (coercion loss : FactStatus) :
    coercionLiability.expected coercion loss = .established ↔
      coercion = .established ∧ loss = .established := by
  cases coercion <;> cases loss <;> decide

theorem coercion_liability_negated_iff (coercion loss : FactStatus) :
    coercionLiability.expected coercion loss = .negated ↔
      coercion = .negated ∨ loss = .negated := by
  cases coercion <;> cases loss <;> decide

theorem coercion_liability_undetermined_iff (coercion loss : FactStatus) :
    coercionLiability.expected coercion loss = .undetermined ↔
      (coercion ≠ .negated ∧ loss ≠ .negated) ∧
        (coercion = .undetermined ∨ loss = .undetermined) := by
  cases coercion <;> cases loss <;> decide

theorem coercion_liability_requires_loss (coercion : FactStatus) :
    coercionLiability.expected coercion .negated = .negated := by
  cases coercion <;> decide

theorem coercion_liability_boundaries :
    (coercionLiability.expected .established .established) = .established ∧
    (coercionLiability.expected .established .negated) = .negated ∧
    (coercionLiability.expected .negated .established) = .negated ∧
    (coercionLiability.expected .undetermined .established) = .undetermined := by
  decide

theorem coercion_liability_unknown_boundaries :
    (coercionLiability.expected .established .undetermined) = .undetermined ∧
    (coercionLiability.expected .undetermined .negated) = .negated ∧
    (coercionLiability.expected .negated .undetermined) = .negated := by
  decide

/-! ## 第38条 截留或者挪用农业技术推广资金的处分与刑事责任 -/

/-- 第38条的两项后果：处分、刑事责任。 -/
@[legal_model] structure ExtensionFundsLiability where
  /-- 对直接负责的主管人员和其他直接责任人员依法给予处分 -/
  discipline : FactStatus
  /-- 构成犯罪时的刑事责任 -/
  criminalLiability : FactStatus

@[legal_model] def extensionFundsLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → ExtensionFundsLiability) :=
  ⟨{ source := ⟨⟨.registered "cn_05_014", "2024-04-26", 38, "1"⟩,
       "违反本法规定，截留或者挪用用于农业技术推广的资金的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "截留或者挪用用于农业技术推广的资金的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。两项行为任一成立即触发处分。"
     scopeNote := "只核第38条处分与刑事责任两条通道的触发，不判断处分种类与幅度、罪名及其构成要件；行为要件与第28条第4款一致。"
     externalFacts := [
       "截留用于农业技术推广的资金的事实",
       "挪用用于农业技术推广的资金的事实",
       "是否构成犯罪"
     ] },
   fun intercept divert crime =>
     let conduct := intercept.or divert
     { discipline := conduct
       criminalLiability := conduct.and crime }⟩

theorem extension_funds_discipline_iff (intercept divert crime : FactStatus) :
    (extensionFundsLiability.expected intercept divert crime).discipline = .established ↔
      intercept = .established ∨ divert = .established := by
  cases intercept <;> cases divert <;> cases crime <;> decide

theorem extension_funds_discipline_negated_iff (intercept divert crime : FactStatus) :
    (extensionFundsLiability.expected intercept divert crime).discipline = .negated ↔
      intercept = .negated ∧ divert = .negated := by
  cases intercept <;> cases divert <;> cases crime <;> decide

theorem extension_funds_discipline_undetermined_iff (intercept divert crime : FactStatus) :
    (extensionFundsLiability.expected intercept divert crime).discipline = .undetermined ↔
      (intercept ≠ .established ∧ divert ≠ .established) ∧
        (intercept = .undetermined ∨ divert = .undetermined) := by
  cases intercept <;> cases divert <;> cases crime <;> decide

theorem extension_funds_criminal_iff (intercept divert crime : FactStatus) :
    (extensionFundsLiability.expected intercept divert crime).criminalLiability = .established ↔
      (intercept = .established ∨ divert = .established) ∧ crime = .established := by
  cases intercept <;> cases divert <;> cases crime <;> decide

theorem extension_funds_criminal_negated_iff (intercept divert crime : FactStatus) :
    (extensionFundsLiability.expected intercept divert crime).criminalLiability = .negated ↔
      (intercept = .negated ∧ divert = .negated) ∨ crime = .negated := by
  cases intercept <;> cases divert <;> cases crime <;> decide

theorem extension_funds_criminal_undetermined_iff (intercept divert crime : FactStatus) :
    (extensionFundsLiability.expected intercept divert crime).criminalLiability = .undetermined ↔
      ¬(intercept = .negated ∧ divert = .negated) ∧ crime ≠ .negated ∧
        (((intercept ≠ .established ∧ divert ≠ .established) ∧
            (intercept = .undetermined ∨ divert = .undetermined)) ∨
          crime = .undetermined) := by
  cases intercept <;> cases divert <;> cases crime <;> decide

theorem extension_funds_each_ground_sufficient :
    (extensionFundsLiability.expected .established .negated .negated).discipline = .established ∧
    (extensionFundsLiability.expected .negated .established .negated).discipline = .established ∧
    (extensionFundsLiability.expected .undetermined .established .negated).discipline = .established ∧
    (extensionFundsLiability.expected .established .negated .undetermined).discipline = .established := by
  decide

theorem extension_funds_boundaries :
    (extensionFundsLiability.expected .established .negated .negated).criminalLiability = .negated ∧
    (extensionFundsLiability.expected .established .negated .established).criminalLiability = .established ∧
    (extensionFundsLiability.expected .negated .negated .established).criminalLiability = .negated ∧
    (extensionFundsLiability.expected .negated .negated .negated).discipline = .negated := by
  decide

theorem extension_funds_unknown_boundaries :
    (extensionFundsLiability.expected .undetermined .negated .established).criminalLiability = .undetermined ∧
    (extensionFundsLiability.expected .established .negated .undetermined).criminalLiability = .undetermined ∧
    (extensionFundsLiability.expected .undetermined .negated .negated).discipline = .undetermined := by
  decide

end CnLaw.Semantics.Economic.AgriculturalExtension.Liability
