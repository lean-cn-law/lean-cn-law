# 法条与 Lean 4 声明映射：《保险法》与《企业破产法》三项跨条文算术与顺位张力

> 本分片由 `python scripts/sync_registry.py --sync-mapping` 自动汇总至 [`docs/legal-mapping.md`](../../legal-mapping.md)。
> 模块 `CnLaw.Findings.InsuranceBankruptcyTensionDiscoveries`，命名空间 `CnLaw.Findings.InsuranceBankruptcyTensionDiscoveries`。

## 全国 300 部法律规范张力筛查：《保险法》与《企业破产法》三项跨条文张力与多解释对照

承接全国 300 部现行法律 2,079 组同主体规范张力全量去重筛查，针对既有 770 项复核总清单尚未收录的三项民商法典型算术与顺位张力，逐字绑定《保险法》（`cn_03_010`）、《保险法司法解释（三）》第 16 条第 2 款及《企业破产法》（`cn_03_020`）原文，在纯 Lean 4.36.0 内核中给出精确整数算术（“分”）证明、单调性倒挂定理、正常对照、单字段翻转回归与严格分域的多解释对照。[Lean 模型](../../../CnLaw/Findings/InsuranceBankruptcyTensionDiscoveries.lean)

| 涉及法律、版本与官方语料 | 规范张力、算术/顺位证明与多解释边界 | Lean 公开定理（`CnLaw.Findings.InsuranceBankruptcyTensionDiscoveries.*`） |
|---|---|---|
| 《保险法》（2015 修正，2015-04-24 施行）第 32 条第 1–2 款、第 16 条第 2、4 款（[`corpus/national/cn_03_010/articles/第016条.md`](../../../corpus/national/cn_03_010/articles/第016条.md)、[`第032条.md`](../../../corpus/national/cn_03_010/articles/第032条.md)） | 未超承保年龄上限故意虚报年龄且少交保费时，第 32 条第 2 款不得解约而按实付/应付保费比例给付（40 万元），第 16 条第 2、4 款则可解约、给付 0 元且不退保费；且强行适用第 16 条第 4 款会造成比超龄不可保依第 32 条第 1 款退还现金价值更重的严格退费单调性倒挂。同步证成非故意误报无冲突对照、仅翻转 `isIntentional` 回归及争议域精确分歧。 | `insurance_art32_art16_deliberate_age_misstatement_clash`、`insurance_art32_art16_refund_monotonicity_inversion`、`insurance_art32_art16_non_intentional_control`、`insurance_art32_art16_intentional_toggle_regression`、`insurance_art32_art16_interpretations_disagree_exact` |
| 《保险法》第 42 条第 1 款第（三）项、第 43 条第 1–2 款（[`第042条.md`](../../../corpus/national/cn_03_010/articles/第042条.md)、[`第043条.md`](../../../corpus/national/cn_03_010/articles/第043条.md)），衔接《保险法司法解释（三）》第 16 条第 2 款 | 投保人与唯一受益人身份竞合并故意杀害被保险人时，第 43 条第 2 款丧失受益权精准触发第 42 条第 1 款第（三）项全额作为遗产给付，与第 43 条第 1 款保险人免责（满两年仅依解释三第 16 条第 2 款向被保险人继承人退现价）直接冲突。同步证成不同主体对照、仅翻转 `actorIsPolicyholder` 回归、两派优先序分歧及但书补丁消解。 | `insurance_art42_art43_identity_overlap_clash`、`insurance_art42_art43_distinct_actor_control`、`insurance_art42_art43_policyholder_toggle_regression`、`insurance_art42_art43_interpretations_disagree`、`insurance_art42_art43_priority_patch_eliminates_clash` |
| 《企业破产法》（2006 通过，2007-06-01 施行）第 100 条第 2–3 款、第 103 条第 1–2 款（[`corpus/enterprise_bankruptcy_law.md`](../../../corpus/enterprise_bankruptcy_law.md)） | 欺诈和解协议被裁定无效时，第 100 条第 3 款禁止未申报和解债权人在执行期间行使权利（受偿恒为 0），导致“静态全员口径”下第 103 条第 2 款免返还保护盾整体坍塌归零，“静态仅限已申报口径”下剩余财产不足时破坏同顺位平等受偿；同步证成全员已申报同等受偿对照、静态全员（0 分）/ 动态清算均分（25 万元）/ 静态仅已申报（30 万元）三派精确分离，以及跨解释稳健性否定元定理。 | `bankruptcy_art100_art103_static_all_shield_collapses_zero`、`bankruptcy_art100_art103_static_declared_breaks_pari_passu`、`bankruptcy_art100_art103_all_declared_equal_control`、`bankruptcy_art100_art103_three_readings_pairwise_disagree`、`bankruptcy_art103_single_reading_not_robust` |
