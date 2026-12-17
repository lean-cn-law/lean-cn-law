## 人脸识别处理个人信息的民事侵害、同意抗辩、物业门禁与不溯及既往边界

[《最高人民法院关于审理使用人脸识别技术处理个人信息相关民事案件适用法律若干问题的规定》](https://www.court.gov.cn/fabu/xiangqing/315851.html)（法释〔2021〕15号，2021 年 6 月 8 日公布，2021 年 8 月 1 日施行）第 2、4、5、6、8、9、10、11、12、16 条对应 `CnLaw.Semantics.CivilCommercial.PersonalityRights.FacialRecognitionRules`。

- **版本与施行边界（第 16 条）**：`facialRecognitionFamily` 与 `commencement` 绑定整法 2021-08-01 施行登记；`applicableByConductDate` 及 `art16p2_applicable_iff`、`art16p2_inapplicable_before_effective_date`、`art16p2_effective_boundary` 核验行为发生于 2021-07-31 之前不适用本规定、2021-08-01 及以后适用、日期未核定保持待定。
- **侵害情形与同意抗辩（第 2、4 条）**：`infringementEstablished`（`art2_infringement_iff`）逐项刻画第 2 条八类侵害人格权益情形的析取结构；`consentDefenseRejected`（`art4_consent_defense_rejected_iff`、`art4_necessary_service_shields_item1`、`art4_bundled_rejects_even_if_necessary`）核验第 4 条三类无效同意抗辩及第（一）项“属于提供产品或者服务所必需”的除外边界。
- **免责联动与举证责任（第 5 条、第 6 条第 3 款）**：`civilLiabilityExempt` 联合核验第 5 条五类免责事由与第 4 条无效同意抗辩，`art4_invalid_consent_blocks_art5_item4` 证明无效同意阻断第 5 条第（四）项免责，`art5_emergency_survives_art4_rejection` 证明非同意免责事由独立存续；`exemptionBurdenSatisfied`（`art6p3_unproved_exemption_fails`）核验信息处理者就第 5 条免责承担举证责任。
- **维权开支、禁令、物业刷脸、格式条款与删除权（第 8–12 条）**：`recoverablePropertyDamagesFen` 以精确整数分核算财产损失、调查取证合理费用与酌定合理律师费（`art8_damages_formula`、`art8_undetermined_not_silently_zero`、`art8_lawyer_fee_strictly_increases`）；`injunctionPrerequisitesMet`（`art9_injunction_iff`）核验禁令三要件；`propertyAlternativeAccessSupported`（`art10p1_alternative_access_iff`、`art10p1_not_triggered_when_alternative_already_provided`）核验物业唯一刷脸门禁的替代验证请求权；`standardClauseInvalid`（`art11_standard_clause_invalid_iff`）核验三类无效格式条款；`deletionClaimSupported`（`art12_deletion_claim_iff`、`art12_silence_in_contract_is_no_defense`）证明违约场景下“未约定删除”不构成抗辩。

本模块将第 3 条综合考量因素、第 7 条多主体过错比例、第 8 条律师费合理金额酌定、第 9 条禁令个案裁量以及未核定事实均显式保留为外部输入或 `FactStatus.undetermined`，不替代法官个案裁判；死者近亲属依第 15 条转致《民法典》第 994 条请求权见 `CnLaw.Semantics.DeceasedPersonality`。
