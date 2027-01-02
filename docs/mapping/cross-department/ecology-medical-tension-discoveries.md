# 法条与 Lean 4 声明映射：2026 年《生态环境法典》与《民法典》医疗损害两项规范张力

> 本分片由 `python scripts/sync_registry.py --sync-mapping` 自动汇总至 [`docs/legal-mapping.md`](../../legal-mapping.md)。
> 模块 `CnLaw.Findings.EcologyMedicalTensionDiscoveries`，命名空间 `CnLaw.Findings.EcologyMedicalTensionDiscoveries`。

## 2026 年《生态环境法典》事前应急漏罚与《民法典》医疗知情同意免责冲突

承接全国 300 部现行法律 2,079 组同主体规范张力全量去重筛查，针对既有 770 项复核总清单尚未收录的两项跨部门典型张力，逐字绑定 2026 年《生态环境法典》（`cn_07_001`）、《民法典》（`cn_03_001`）及《医疗损害责任司法解释》第 17 条原文，在纯 Lean 4.36.0 内核中给出全称量化证明、正常对照、单字段回归与严格分域的多解释对照。[Lean 模型](../../../CnLaw/Findings/EcologyMedicalTensionDiscoveries.lean)

| 涉及法律、版本与官方语料 | 规范张力、对照边界与回归证明 | Lean 公开定理（`CnLaw.Findings.EcologyMedicalTensionDiscoveries.*`） |
|---|---|---|
| 《生态环境法典》（2026 通过，2026-08-15 施行，`cn_07_001`）第 121 条、第 1235 条、第 1130 条、第 1159 条、第 1228 条、第 1239 条（[`第0121条.md`](../../../corpus/national/cn_07_001/articles/第0121条.md)、[`第1235条.md`](../../../corpus/national/cn_07_001/articles/第1235条.md)） | 第 121 条规定生产经营者事前风险防控、隐患排查消除、储备应急物资与定期演练义务，但全典兜底事前罚则第 1235 条封闭列举预案、备案、器材三项，致使全主体定期演练义务与一般涉水/工业企业隐患消除义务在本法典内无事前罚则；同步证成已覆盖义务对照、仅翻转义务类型回归、法典内漏罚与第 1239 条外部转致两派分歧及第 1235 条全覆盖补丁。 | `ecology2026_art121_periodic_drill_universally_unpenalized`、`ecology2026_art121_general_hazard_duty_unpenalized`、`ecology2026_art1235_covered_obligations_control`、`ecology2026_art121_obligation_toggle_regression`、`ecology2026_art121_interpretations_disagree`、`ecology2026_art1235_patched_covers_all_preincident_duties` |
| 《民法典》（2020 通过，2021-01-01 施行）第 1219 条第 2 款、第 1224 条第 1 款第（三）项及第 2 款（[`corpus/civil_code_tort.md`](../../../corpus/civil_code_tort.md)），衔接《医疗损害责任司法解释》第 17 条 | 非紧急诊疗中未尽知情同意说明义务造成患者实际人身损害且病情限于当时医疗水平难以诊疗时，第 1219 条第 2 款应当赔偿与第 1224 条第 1 款第（三）项字面免责（第 2 款仅回补第 1 项）正面冲突；同步证成第 1 项回补/紧急抢救/无人身损害三项对照、单字段翻转回归、字面免责与规范目的限缩精确分歧、第 2 款扩域补丁及稳健性否定元定理。 | `medical_art1219_art1224_item3_literal_clash`、`medical_art1219_art1224_item1_and_emergency_controls`、`medical_art1219_art1224_harm_and_level_toggle_regression`、`medical_art1219_art1224_interpretations_disagree_exact`、`medical_art1224_p2_extended_patch_eliminates_clash`、`medical_art1224_literal_exemption_not_robust` |
