# 《治安管理处罚法》（2025年修订）第 134–136、138、142、144 条与记录封存冲突映射

- **模块路径**：`CnLaw/Semantics/Administrative/PublicSecurityPenalty/SealingAndSupplementaryRules.lean`
- **命名空间**：`CnLaw.Semantics.Administrative.PublicSecurityPenalty.SealingAndSupplementaryRules`
- **主法源**：《中华人民共和国治安管理处罚法》（2025-06-27 修订、2026-01-01 施行，`cn_04_046`）
- **跨法桥接**：`HainanFtp.DutyFreeDiscredit`（第 3/5 条三年公示期）、`Criminal.Sentencing.OccupationalBan`（刑法第 37 条之一从业禁止）
- **避撞说明**：不触碰在审 PR #4166/#4167/#4169 及既有 5 个程序模块（第 90–130 条范围）

## 一、核心规则与定理映射表

| 法条范围 | 核心模型与定理 | 法学含义与核验边界 |
| :--- | :--- | :--- |
| 第 134 条 | `art134PublicOfficialNotice`、`art134_official_notice_iff` | 公职人员受治安管理处罚且需给予政务处分时应当及时通报监察机关 |
| 第 135 条 | `art135FineSeparationCompliant`、`art135_fine_separation_iff` | 罚缴分离、全额上缴国库、禁止返还与禁止挂钩经费保障 |
| 第 136 条 | `art136RecordSealing`、`art136_sealing_and_exceptions_iff` | 治安违法记录封存并禁止对外公开；两类查询例外及法定保密义务 |
| 第 136 条冲突 | `art136VsLocalDiscreditPublicityConflict`、`art136_conflicts_with_public_security_discredit_publicity` | 仅受治安管理处罚（非犯罪）却被地方失信名单公开公示三年时触发直接冲突 |
| 第 138 条 | `art138PersonalInfoUseAllowed`、`art138_personal_info_iff` | 办案个人信息与样本严禁用于无关用途或出售对外提供 |
| 第 142 条 | `art142CoastGuardAuthority`、`art142_coast_guard_iff` | 海警机构履行海上治安管理职责行使本法规定公安机关职权 |
| 第 144 条 | `art144InForce2025Revision`、`art144_in_force_iff` | `2026-01-01` 起施行，严格按历法日期边界核验 |

## 二、规范边界声明

- 本模块仅刻画 2025 年修订《治安管理处罚法》第 134–136、138、142、144 条文义规则及与地方失信公示条款的逻辑冲突边界，不替代上位“国家规定”的逐项效力认定。
- 三值强克莱尼判定函数中，未定值仅在可能决定当前输出时保持待查，不被静默坍缩为否定（强克莱尼并非刑事证明标准）。
