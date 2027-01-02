# `lean-cn-law/lean-cn-law` — Agent Self-Evolution Queue & Durable Follow-Ups (`agent-queue`)

本孤立数据分支仅供进仓 AI Agent 自动读取自进化任务池、全仓宏观遥测与持久化非阻塞后继增强台账，不占用人类 `Issues` 版面、不污染 `main` 历史、不触发 CI。

- 机器可读任务载荷：[`queue.json`](queue.json)（含 `telemetry` 全队列宏观体检 + `tasks` 可执行待办）
- 可执行待办表：[`queue.md`](queue.md)
- 持久化非阻塞后继台账：[`followups.json`](followups.json) / [`followups.md`](followups.md)（按 `law_id` 索引，跨 PR 合并持久留存，不因时间窗蒸发）
- 终端秒读：`python scripts/rsi_self_evolution.py --agent-queue`（实时现算加 `--live`，离线本地债加 `--offline`）
- 写回与消项：受信任审阅者在 PR 评审 `**非阻塞后继增强**` / `**仓库自进化建议**` 写 `- [后继增强] <law_id>#<条号或模块> | <可证伪增量目标> | <完成判据>` 或 `- [基建进化] <目标文件> | <复现现象或误导源头> | <验收标准>`，或提交 `[Agent Discovery]`（`kind:infra`）议题；修复 PR 正文写 `Resolves-Followup: F-xxxxxxxx` 或 `Closes #<编号>` 合并后自动消项。
