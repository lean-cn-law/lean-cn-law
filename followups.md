## [Durable Follow-Ups] 持久化非阻塞后继增强台账（lean-cn-law/lean-cn-law · `2026-12-26T15:16Z`）

> 本台账保存在孤立分支 `agent-queue`，跨越 PR 合并与时间窗持久留存，不会随合并蒸发。
> 登记方式：受信任审阅者在 PR 评审 `**非阻塞后继增强**` 或 `**仓库自进化建议**` 写 `- [后继增强] <law_id>#<条号或模块> | <可证伪增量目标> | <完成判据>` 或 `- [基建进化] <目标文件> | <复现现象或误导源头> | <减法或自动化验收标准>`。
> 消项方式：后续 PR 正文写 `Resolves-Followup: F-xxxxxxxx` 合并后自动结案；不再需要时在 PR 评论写 `Dismiss-Followup: F-xxxxxxxx <理由>` 或 `Supersede-Followup: F-xxxxxxxx <替代说明>`。

- 当前待接力：**1** 条法条/模块后继增强 · **1** 条仓库基建进化

### 一、按法律/模块索引的非阻塞后继增强

| ID | 目标 | 可证伪增量目标 / 现象 | 完成判据 | 来源 PR |
|---|---|---|---|---|
| `F-03ed2f19` | network_data_security_regulation#15 | 与同目录多数模块对齐补 NormClause/EnumerationMapping（及 norm_projection）枚举投影 | 新增投影后 conformance 与 theorem_map 检查仍通过；当前 CI 未强制、PR 亦未宣称，不构成合入条件 | #4009 |

### 二、仓库基建与治理进化规格

| ID | 目标 | 可证伪增量目标 / 现象 | 完成判据 | 来源 PR |
|---|---|---|---|---|
| `F-a9267199` | scripts/semantic_mutation_check.py 下游声明解析 | 扩展变体在下游带文档注释定理处被证明拦下时，报错锚在文档注释行而下游解析未启用文档注释定位，仍可能记为无效而非被拦下，作者已明示本 PR 不处理下游 | 下游解析与扩展运行同口径启用文档注释定位，并补下游文档注释定理正例与屏障负例，core-only 基准不变 | #4132 |
