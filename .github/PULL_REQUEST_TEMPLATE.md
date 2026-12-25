<!-- 正文默认简短、自然地写给人类看：讲清改动目的、关键判断或需要人注意的风险与分歧，不把行文框死为固定套话；请勿遗留私聊临时方案代号（如孤立的“方案 A / 方案 1”“刚才说的”）或未附语境的裸 `#编号`。 -->
<!-- 若本 PR 完整解决某一开放 Issue，请写 `Closes #<编号>`；触及高影响基建路径时，在摘要或下方折叠区写明对在途开放 PR 的影响评估。 -->

简要说明本 PR 做了什么、为什么做，以及有无需要人类注意的风险或分歧：

<details>
<summary>以下供 AI Agent 查阅，人类读者可直接跳过</summary>

<!-- 仅全国法律专题保留审查导航，其他 PR 可删除至“PR 类型”。For other PRs, remove this block up to PR Category. -->
### 全国法律专题审查导航 / National Statute Review Guide

> [!NOTE]
> **请独立审查。** 导航仅供定位。请先核对官方原文和完整变更，留意遗漏的例外、反例及其他合理解释。
>
> **Review independently.** Check the official text and full diff for exceptions, counterexamples and alternative readings.

<!-- 用中性问题说明场景，注明新增、补登记或修正。Ask a neutral question and identify new models, backfills or corrections. -->
- 核验问题 / Review question:
- 范围、版本与生效日期 / Scope, edition and effective date:
<!-- 单任务填写下行。多任务合批时改用下方索引，每张原卡一行。For one task use this line. For a batch use the index instead, one row per original card. -->
- 看板、登记分片与双语映射 / Project item, evidence shard and bilingual mappings:

**批量任务索引 / Batch task index**

| 任务与原卡 / Task and card | 场景编号 / Scenario IDs | 验收结果及证据 / Results and evidence |
| --- | --- | --- |
| A · 原卡链接 / Card link | A1, A2 | 逐项结果、分片和双语映射 / Results by scenario, shard and both mappings |
| B · 原卡链接 / Card link | B1 | 逐项结果、分片和双语映射 / Results by scenario, shard and both mappings |

<!-- 删除不适用的表格。单场景可用三列，多场景每个场景一行，证明链接固定到本次 HEAD 和行号。 -->
| 官方法源 / Official source | 关键边界 / Boundary | Lean 证明 / Proof |
| --- | --- | --- |
| 法规、条款及官方链接 / Article and official link | 哪个事实改变了结果？ / Which fact changes the outcome? | 定理及行链接 / Theorem and line link |

| 官方法源 / Official source | 验证场景 / Scenario | 关键边界 / Boundary | Lean 模型与证明 / Lean model and proof |
| --- | --- | --- | --- |
| 法规、条款及官方链接 / Article and official link | A1 · 场景 / Scenario | 改变哪个事实？ / Which fact changes? | 定理及行链接 / Theorem and line link |
| 法规、条款及官方链接 / Article and official link | A2 · 场景 / Scenario | 改变哪个事实？ / Which fact changes? | 定理及行链接 / Theorem and line link |

**建模前提、反例与未决分歧 / Assumptions, counterexamples and open questions**（有实质风险或待人工拍板事项的，请同步在折叠区外简述）

### PR 类型 / PR Category
<!-- 可多选。请在摘要或上表中给出关键事实的原始链接和验证位置。已有证据无需重复，审查结论留给审查者。 -->

- [ ] 法条语义与语料 · 官方原文、版次和适用条件 / Legal models and corpus · official text, edition and conditions
- [ ] 数学证明与核验 · 目标函数、定理和适用域 / Proofs and verification · function, theorem and domain
- [ ] 法律发现与缺陷 · 可达反例及定性依据 / Legal findings · reachable example and grounds for classification
- [ ] 通用内核与架构 · 接口约束和调用方 / Kernel and architecture · contracts and callers
- [ ] 工程与自动化 · 复现步骤和回归结果 / Engineering and automation · reproduction and regression results
- [ ] 研究报告与文档 · 数据来源、口径和结论范围 / Research and docs · data, definitions and scope
- [ ] 治理与审查流程 · 适用对象、在途影响及过渡 / Governance and review · affected users, open PRs and transition

### 送审状态、隔离与核验清单 / Status, Isolation & Verification Checklist

<!-- 如需显式声明保留草稿（避免自动提醒与 6 小时接力），可在标题、正文、标签或评论中使用：WIP / DO NOT MERGE / keep-draft / negative-control / 负控 / 保留草稿 / 请勿接管 -->

- [ ] **已确认送审状态**（Ready for review）：完成本地自检后已直接以 Ready 提交，或已将草稿转为 `Ready for review`（[送审检查](https://github.com/lean-cn-law/lean-cn-law/blob/main/.agents/skills/lean-cn-law-pr-repair/ready.md)；超过 6 小时无作者动静的阻塞 Ready PR 与未声明保留的 Draft PR 经核实后可按[维护者 6 小时接力代修规范](https://github.com/lean-cn-law/lean-cn-law/blob/main/.agents/skills/lean-cn-law-pr-repair/maintainer-finish.md)接力补齐并送独立复审）
- [ ] **按法/按章合批与零冲突热点隔离**：同一部法律或专题按章合批；专题 PR 仅修改自身模块、覆盖分片与双语映射，**未手改**全仓自动生成热点或已冻结历史归档，工程/形式化 PR 未混入 `site/public/` 公众报告
- [ ] **版权合规与法条忠实**：`corpus/` 仅收录公有领域官方规范文本，未提交受著作权保护的商业专著或数据库片段；引文逐字核对官方原文，诚实区分立法瑕疵（`legislativeDefect`）、解释空白（`interpretiveGap`）与有意留白（`constructiveLeave`）；新增发现已列明跨规范核验来源与日期
- [ ] **数字断言同步与纯内核**：覆盖分片、定理计数等数字断言已由脚本复算并在末次提交后同步；`CnLaw/` 与 `Main.lean` 零 `sorry`、`admit`、`native_decide`、自定义 `axiom` 或模块顶层 `set_option maxRecDepth`
- [ ] **UTF-8 无 BOM + LF 换行与本地核验**：修改站点渲染文档时已同步 `python scripts/build_site.py --exclude-phase3`；提交前通过 `python scripts/verify_all.py --base "<base-ref>"`，提交进入本地 `HEAD` 后通过 `python scripts/preflight_pr.py --base "<base-ref>"`（或增量 `check_semantics_conformance.py --base "<base-ref>"`）

### 独立审查入口 / Independent Review

> 本 PR 转为 `Ready for review` 后，由未参与撰写的独立审查者按 [`.agents/skills/lean-cn-law-pr-review/SKILL.md`](https://github.com/lean-cn-law/lean-cn-law/blob/main/.agents/skills/lean-cn-law-pr-review/SKILL.md) 与 [`protocol.md`](https://github.com/lean-cn-law/lean-cn-law/blob/main/.agents/skills/lean-cn-law-pr-review/protocol.md) 提交独立审查（外层简短自然说明结论与核心要点，内层 `<details>` 收纳规范中文标签的机审明细与 `VERDICT`）。作者无需在 PR 正文预填审查结论。

</details>
