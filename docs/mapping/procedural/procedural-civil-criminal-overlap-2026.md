# 《法释〔2026〕19号》民刑交叉与法秩序相对性形式化映射

- **模块路径**：`CnLaw/Semantics/Procedural/CivilCriminalOverlap/ParallelTrialAndOrderRelativity.lean`
- **命名空间**：`CnLaw.Semantics.Procedural.CivilCriminalOverlap.ParallelTrialAndOrderRelativity`
- **主法源**：《最高人民法院关于审理涉及刑事犯罪的民事纠纷案件若干问题的规定》（`法释〔2026〕19号`，2025-08-25 通过、2026-09-22 施行，已登记语料标识 `civil_criminal_overlap`，版本键 `"2025-08-25"`）

## 一、核心规则与定理映射表

| 法条范围 | 核心模型与定理 | 法学含义与核验边界 |
| :--- | :--- | :--- |
| 第 2–5 条 | `art2IsSameFact`、`art3_5ParallelTrialAndStay`、`art2_same_fact_iff`、`art4_parallel_trial_and_stay_iff` | 界分同一事实与关联事实；非同一事实分别审理，同一事实或状态待查返回 `.undeterminedProcedure`；仅在“基本事实须依赖未审结刑事结果”时中止 |
| 第 6 条 | `art6CriminalJudgmentFactBinding`、`art6_fact_binding_and_escalation_verified` | 生效刑判认定事实免证（有足以推翻相反证据除外）；推翻定罪量刑事实函告原法院并视情上报共同上级法院 |
| 第 8 条 | `art8ProofStandardRelativity`、`art8_proof_standard_relativity_iff` | 刑事未达证明标准未认定的事实，民事达到证明标准的可依法认定（双轨证明标准相对性） |
| 第 9、14 条 | `art9CivilDeductionSupported`、`art14IllegalFundraisingExecStay`、`art9_civil_deduction_iff`、`art14_fundraising_exec_stay_iff` | 刑事追缴退赔部分在民事裁判及执行中扣减；非法集资等犯罪执行建模中止执行条件与已执行部分扣减条件（移送与终结依条文衔接） |
| 第 15–16 条 | `art15NoCriminalLiabilityCivilProceeds`、`art15_civil_proceeds_iff` | 建模第 15 条第 1 款四类情形下基于同一事实提起民事诉讼应当依法受理（第 15 条第 2 款与第 16 条作伴随引据） |
| 第 17–20 条 | `art17_20CriminalContractValidity`、`art19_20_contract_validity_verified` | 全部采用三值 `FactStatus` 输入；驳回恶意串通无效主张并区分“是否对组织生效”；无权非表见代理增设过错门控 |

## 二、规范边界声明

- 本模块仅刻画《法释〔2026〕19号》文本结构与逻辑关系，不替代个案中基本事实相同性、相反证据证明力或相对人过错程度的实质审查。
- 三值强克莱尼判定函数中，未定值仅在可能决定当前输出时保持待查，不被静默坍缩为否定（强克莱尼并非刑事证明标准）。
