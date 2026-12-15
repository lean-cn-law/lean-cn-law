# Track G — 治理、决策与 Agent 协作专项清单

> **仅当 PR 改动 `AGENTS.md`、`GOVERNANCE.md`、`docs/decisions.md`、`docs/{,en/}maintainer-playbook.md`、`CONTRIBUTING*`、`.agents/skills/`、`.github/PULL_REQUEST_TEMPLATE.md` 或 `.github/CODEOWNERS` 时读取本文件。**

## 逐项核查

1. **扁平平等共治原则**：
   - 每一位 Maintainer 及部门/单法/技术/社区负责人均与 GitHub Owner 处于同等共治地位，不把日常治理、RSI 或方向决策单点推给某一位特定 Owner；
   - 公开文档与技能中不使用将单一成员设为最高决策者的个人等级化头衔（直接写具体 GitHub 账号或姓名），也不把历史兼容标签 `needs-owner-decision` 误写为单人审批队列；
   - 区分“社区独立审查约定”与“GitHub 平台 Ruleset 必需检查”（当前平台必需检查为 `verify` 与 `verify-national`，`required_approving_review_count=0`，`required_review_thread_resolution=true`）。
2. **单一数据源（SSOT）与渐进式披露**：
   - 同一套操作细则、审查清单或回执策略只在一处权威维护，其他入口仅作精简路由指向，杜绝在 `docs/` 与 `.agents/skills/` 之间重复抄写长清单；
   - 入口文件保持短小聚焦，按需拆分子清单，避免一次性向 Agent 上下文灌入无关长文。
3. **中英文语言边界**：
   - 面向外部人类读者的 `README`、官网门户、贡献指南与公开/研究报告保持中英双语；
   - 面向 AI Agent 与内部维护协作的治理文档（如 `docs/decisions.md`、`.agents/skills/lean-cn-law-pr-review/` 细则）保持精炼中文单语，不强制双语冗余。
4. **命令真实性、链接完整与平台同步**：
   - 文本中列出的所有 `python scripts/...` 命令及参数与当前脚本实际 `argparse` 定义一致，无过时选项或无法直接执行的残缺调用；
   - `.agents/skills/**/*.md` 全部仓库内相对链接有效（运行 `python -m unittest scripts/tests/test_contribution_brief.py scripts/tests/test_repo_infra.py` 验证）；
   - 若改动涉及 `docs/decisions.md`，新决策显式标注取代关系且不篡改 `docs/audit-log.md` 或冻结历史归档；
   - 若改动入口工作流或审查协议，确认 `.agents/skills/README.md` 试用表覆盖对应回放场景，且 `scripts/repo_rsi_digest.py` 解析契约同步更新；
   - 若改动 `.github/CODEOWNERS`，确认无全局 `*` 通配符且符合反邮件轰炸与 `test_triage_and_rsi.py` 路由断言。
