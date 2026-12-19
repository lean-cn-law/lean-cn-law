# 海南自由贸易港游艇产业促进条例（2022-07-01）语义映射

模型：[`CnLaw/Semantics/Administrative/HainanFtp/YachtIndustryPromotion.lean`](../../../CnLaw/Semantics/Administrative/HainanFtp/YachtIndustryPromotion.lean)，法源键 `hainan_ftp_yacht_industry_2022`，版本字样 `2022-07-01`。原文依据《海南自由贸易港游艇产业促进条例》共 56 条；金额统一换算为整数分（1 万元 = 1_000_000 分）。

| 条文 | Lean 定义/定理 |
|---|---|
| 第2条、第55条第1项 | `art2Art55ExclusionList`、`art2Art55ExclusionMapping`、`art2Art55YachtScope`；定理 `art2_any_exclusion_established_negates`、`art2_exclusion_undetermined_stays_pending`、`art2_no_exclusion_power_boundary` |
| 第22条第1款 | `art22RegistrationEligibility`；定理 `art22_registration_eligibility_boundary` |
| 第24条 | `art24AgeRelaxation`；定理 `art24_age_boundary`（船龄上限 5，边界 5/6；原文未规定基准船龄） |
| 第25条第2款 | `art25LeasingOperatorQualification`；定理 `art25_leasing_operator_age_boundary`（年龄边界 65/66） |
| 第25条第3款 | `art25CertificateReplacement`、`art25ShortTermNoReplacement`；定理 `art25_certificate_route_boundary` |
| 第26条 | `art26PassengerShipRegimeRequired`；定理 `art26_quota_boundary`（边界 29/30） |
| 第27条 | `art27RealNameCompliance`；定理 `art27_real_name_compliance_iff` |
| 第28条第1款 | `art28NavigationRules`、`art28NavigationRulesMapping`、`art28NavigationCompliance`、`art28NightNavigation`；定理 `art28_navigation_compliance_iff`、`art28_night_navigation_boundary` |
| 第28条第2款 | `art28EntryExitProhibited`；定理 `art28_entry_exit_prohibited_boundary` |
| 第31条第2款、第3款 | `art31LeaseDuties`、`art31LeaseDutiesMapping`、`art31DutyCompliance`、`art31BeyondTwentyNmProhibited`；定理 `art31_five_duties_compliance_iff`、`art31_coastal_distance_boundary`（“以外”严格大于 20，边界 20/21） |
| 第38条第2款 | `art38BoardingInspectionPrinciple`；定理 `art38_boarding_inspection_boundary` |
| 第46条 | `art46Penalty`；定理 `art46_penalty_boundary` |
| 第47至50条 | `art47Penalty`、`art48Penalty`、`art49Penalty`、`art50Penalty`；定理 `art47_penalty_boundary`、`art48_penalty_boundary`、`art49_penalty_boundary`、`art50_penalty_boundary` |
| 第51条 | `art51Penalty`；定理 `art51_gain_boundary`（违法所得边界 999_999/1_000_000 分）及 `penalty_tiers_share_30000_yuan_endpoints` |
| 第52条 | `art52Subjects`、`art52SubjectsMapping`、`art52LiabilityScope`；定理 `art52_only_public_subjects`、`art52_private_operators_excluded` |
| 第53条、第56条 | `art53ReferralStatus`、`art56EffectiveDate`；定理 `art53_referral_established_iff`、`art56_effective_date`（2022-07-01） |
| 跨法桥接 | `yacht_art84_authorized`、`yacht_penalty_no_ultra_vires`、`yacht_revoke_business_license_defect`、`yacht_rule_fine_cap_defect` |
**模型边界与待法学复核点**
- 第2条与第55条第1项排除类别、机械推进动力装置及“等船舶”外延按外部事实输入；未列明类型能否纳入游艇定义待复核。
- 第24条仅以整年 `Nat` 判定上限 5；原文未规定基准船龄，未设基准船龄比较。
- 第25条第3款“短期”未定义，留作外部 `FactStatus` 输入。
- 第46条情节严重档对操作人员仅规定暂扣至吊销适任证书，未另列罚款，模型将操作人员罚款栏置零；是否并处罚款待法学复核。
- 第51条违法所得以分计，999_999 分与 1_000_000 分适用不同罚款结构，边界为严格小于 1 万元。
**跨法桥接边界**：《立法法》第84条第3款授权路径、地方性法规处罚权限与规章罚款上限仅用于桥接核验，具体补充程序由立法卷宗核实。
