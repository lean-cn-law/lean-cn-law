# 《组织、强迫、引诱、容留、介绍卖淫刑事案件司法解释》（法释〔2017〕13号）形式化映射

- **模块路径**：`CnLaw/Semantics/Criminal/GeneralProvisions/ProstitutionCrimesInterp.lean`
- **命名空间**：`CnLaw.Semantics.Criminal.GeneralProvisions.ProstitutionCrimesInterp`
- **主法源**：《最高人民法院、最高人民检察院关于办理组织、强迫、引诱、容留、介绍卖淫刑事案件适用法律若干问题的解释》（法释〔2017〕13号，2017-07-25 施行）
- **关联主法**：《中华人民共和国刑法》（`cn_08_001`）第 95、234、236、358、359、360 条，桥接 `OrganizingProstitutionCrimes`、`SolicitingProstitutionCrimes` 与 `VenerealDiseaseProstitutionCrime`

## 一、核心规则与定理映射表

| 法条范围 | 核心模型与定理 | 法学含义与核验边界 |
| :--- | :--- | :--- |
| 第 1–5 条 | `art1OrganizingThreshold`、`art2OrganizingSerious`、`art3RouteOf`、`art4OrdinaryStaffExcluded`、`art5AssistingSerious` | 组织卖淫 3 人入罪、100 万元利润情节严重（协助组织 50 万元）；一般保洁收银保安仅领正常薪酬出罪；未达客观门槛且兜底无明确否定时保持待查明 |
| 第 6–7 条 | `art6ForcingSerious`、`art7CombinedWithRapeBridge`、`arts6_7_anchors_and_rape_joinder_bridge` | 强迫不满 14 周岁幼女 1 人即升格情节严重；伴生强奸等直连第 358 条第 3 款强制数罪并罚，无明确否定时保持待查明 |
| 第 8–9 条 | `art8SolicitingThreshold`、`art8GirlJoinderRoute`、`art9SolicitingSerious` | 引诱 1 人入罪、容留介绍 2 人以上或特殊群体 1 人入罪；同时引诱幼女与其他人员时两罪并罚 |
| 第 11–13 条 | `art12HivTransmissionSeriousInjury`、`art13FineFloorFen`、`art12_art13_anchors_and_edges` | 明知 HIV 致染按重伤转依第 234 条第 2 款定罪（注记 2018 年机构更名）；无明确否定时保持待查明；犯罪所得 2 倍以上罚金底线 |

## 二、规范边界声明

- 本模块仅刻画公布原文的法定门槛与跨罪路由，不替代司法机关对“其他情节严重的情形”“正常薪酬”等评价性事实的认定。
- 三值强克莱尼判定函数仅在法定要件存在明确否定时返回否定结论；若各要件无明确否定而仍有事实待查，一律保持待查明状态。
