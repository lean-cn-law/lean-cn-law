# Track E — 工程、数据与自动化专项清单

> **仅当 PR 改动 Python 脚本、单测、CI/工作流、语料清单、JSON/JSONL 台账或生成器时读取本文件。**

## 一、脚本与单元测试

1. **Fail-Closed 与边界回归**：Python 变更具备 fail-closed 输入校验、明确错误退出与正反单元测试（含异常路径、缺失字段与部分抓取/截断状态，不把“缺失/未抓全”静默当成“通过/为空”）。
2. **文件与环境卫生**：全量变更 UTF-8（无 BOM）+ LF（`\n`）换行，无硬编码本地绝对路径、无密钥/令牌泄露、无多余临时文件污染。
3. **热点隔离**：专题 PR 未手改全局自动生成热点（`CnLaw.lean`、`CnLaw/AxiomAudit.lean`、`results/unified_defects_ledger.json`、`site/assets/{defects_ledger,contributors}.json`、`docs/{,en/}legal-mapping.md`、`docs/{,en/}STATUS.md`、`README*.md` 自动同步块、`site/{,en/}{index,docs/dashboard,defects/index,research/phase-3}.html`），并通过 `--check-topic --base <40-char-sha>` 隔离检查。

## 二、CI 与 GitHub Actions 工作流（仅改动 `.github/workflows/` 或 `scripts/verification/` 时必查）

1. **受信任基线与反绕过**：PR 分流（如 `ci_scope.py`）和延迟豁免（如 `normverify_deferrals.json`）必须从受信任基线（`HEAD^1`）读取，待审 PR 无法通过修改分类器或审批文件自放行。
2. **Fork 安全与最小权限**：不使用危险的 `pull_request_target` 检出不可信代码；确认最小 `permissions`、隔离 `environment` 与凭据边界（如 `publish-community.yml` 的 `permissions: {}`、`environment: generated-sync` 与限定目标仓库不变量）。
3. **门禁完整性与分片平衡**：确认 `verify`（含 `verify-core`、4 路 `verify-regressions` 分片及 `verify-advisory`）与 `verify-national` 必需检查名不变；`docs_only` 快速通道仅跳过 Lean 相关步骤，且回归命令断言经实际命令解析而非易绕过的子串匹配；缓存键稳定确定、任务顺序正确。

## 三、语料、解析器与台账（仅改动 `corpus/`、`data/`、`results/`、`docs/review/` JSONL 时必查）

1. **语料指纹与溯源**：`corpus/manifest.json` 整文件 SHA-256 与公有领域来源元数据一致；`Norm` IR 抽取保持路径存在、原文逐字匹配、引用目标存在三道 fail-closed 门禁并输出丢弃统计。
2. **复核事件链纯度**：`results/national_300_semantic_audit/review_events.jsonl`、`docs/review/links/*.jsonl` 与 `docs/review/proof-scope.jsonl` 严格区分认领、意见、异议、模型修订与正式处置，不伪造独立复核记录。
3. **并行冲突预检（按需）**：改动共享脚本或公共数据时，可用 `python scripts/preview_merge.py <branch-a> <branch-b>` 预演并行 PR 冲突。
