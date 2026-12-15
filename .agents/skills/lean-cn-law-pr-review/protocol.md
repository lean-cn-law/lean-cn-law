# Independent PR Audit v2 输出协议与机器解析契约

> 本文件是 `Independent PR Audit v2` 文本格式与 [`scripts/repo_rsi_digest.py`](../../../scripts/repo_rsi_digest.py) 机器解析规则的**唯一事实源**。落笔生成正式 PR Review 前核对本页即可。

## 一、标准输出模板

```markdown
### Independent PR Audit v2 (`<40-char HEAD SHA>`)

**Scope**: E, G
**High-Impact**: REQUIRED

- **Intent**: PASS — <源需求链接 + 可证伪验收条件 + 独立核验结果>
- **System**: PASS — <仓内耦合模块与文档/Skill同步 + 关联Issue/PR/Discussion/Project及跨仓适配核查>
- **Safety**: PASS — <独立只读边界、权限/隐私/归档与宪法底线核查>
- **E**: PASS — <1–2 句精炼结论与实测证据>
- **G**: PASS — <1–2 句精炼结论与实测证据>
- **High-Impact**: PASS — <非作者审查、在途 PR 影响与过渡窗口核查>

**Micro-RSI**
- <可选；仅在有实质重复摩擦或可下沉改进时保留 1–3 条，无发现直接省略整节>

**VERDICT: CONVERGED**
```

- **未命中高影响路径时**：**统一省略** `**High-Impact**: REQUIRED` 与 `- **High-Impact**: ...` 两行（不要写 `N/A`、`NONE` 或 `OPTIONAL`）。
- **命中 `S` 轨道且改动 Lean 语义时**：在 `**Scope**` 与核心三项之间附上中文 `《法条—前提—结论对照表》`（模板见 [`tracks/semantics.md`](tracks/semantics.md)）。
- **存在阻塞项时**：末尾改用 `**VERDICT: CHANGES_REQUIRED**`，并在阻塞项条目中写明精确 `path/to/file:line` 与整改动作；存在证据缺失或需求歧义时将对应项标为 `UNVERIFIED` 并列出所需证据。

## 二、机器解析强制约束（与 `repo_rsi_digest.py` 同步）

| 字段 | 强制约束 |
|---|---|
| 首行标题 | 必须为 ``### Independent PR Audit v2 (`<40位小写十六进制HEAD SHA>`)``，短哈希无效 |
| `Scope` | 出现且仅出现一次；为 `{S, K, E, W, G}` 的非空、无重复子集，逗号分隔，不含未知代码 |
| Core 三项 | `Intent`、`System`、`Safety` 各出现且仅出现一次 |
| 专项条目 | 出现集合必须与 `Scope` 声明**严格相等**，每项恰好一次 |
| `High-Impact` | 声明 `**High-Impact**: REQUIRED` 时必须有且仅有一条 `- **High-Impact**: ...`；未声明时不得出现该条目 |
| 允许状态 | 仅限 `PASS`、`BLOCK`、`UNVERIFIED`；`PASS` 后必须跟非空实质说明（不可仅留空或纯标点） |
| 冲突与未决 | 任何 `BLOCK` 均判为 `CHANGES_REQUIRED`；任何 `UNVERIFIED` 均进入未决阻塞态（阻止收敛，且**不可**被他人 `PASS` 覆盖，仅同一审查者后续完整收敛可解除） |
| 禁止混入物 | 给出 `VERDICT: CONVERGED` 的正式评论中**严禁包含**围栏代码块、`<pre>`/`<code>`、引用块（`>`）或以 `<` 开头的原始 HTML 行；`PASS` 说明中勿出现独立词 `BLOCK`/`FAIL`/`CHANGES_REQUIRED`/`UNVERIFIED`（`BLOCKCHAIN` 等词内子串不受影响） |
| 结论位置 | 唯一一条 `**VERDICT: CONVERGED**` 或 `**VERDICT: CHANGES_REQUIRED**` 必须位于最后一行可见正文（其后最多允许一行 `<sub>...</sub>` 署名） |

## 三、外层高影响校验与 V1 兼容

1. **外层漏报拦截**：`repo_rsi_digest.py` 在文本解析之外，结合 `is_high_impact_infra_path()` 校验 PR 实际改动路径。若 PR 命中高影响路径但 V2 审查遗漏 `High-Impact`，判定为 `High-impact audit required`（不收敛）；若文件抓取因默认预算截断而不完整且未声明 `High-Impact`，保留 `High-impact audit unknown` 未知状态（不误判收敛）。
2. **V1 历史兼容**：解析器保留对历史 `### Independent 3-Track Audit (<40-char SHA>)` 评论的兼容识别，并拦截 V1 评论中额外出现的可见 `BLOCK` 或 `UNVERIFIED` 条目。
3. **四项状态分离**：GitHub 正式 `APPROVED`、独立审查 `CONVERGED`、CI 检查（`verify` / `verify-national`）与未解决异议始终分开记录，互不替代。
