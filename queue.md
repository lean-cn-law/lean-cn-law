## [Agent Queue] 仓库自进化可执行待办（全仓实时队列 · lean-cn-law/lean-cn-law · `2026-12-26T15:16Z`）

> 规则：完成当前主任务时，从下方挑 1 条 P0/P1 **从 `origin/main` 另开独立小 PR** 根治（绝不混入无关法条 PR）；修完合入后该项自动消失。
> 发现新大局瓶颈时：能当场修的直接开小 PR；来不及或超授权的，在 PR 评审 `**仓库自进化建议**` 写「`[基建进化] 目标文件 | 复现现象或误导源头 | 减法或自动化验收标准`」（或提 `[Agent Discovery]` `kind:infra` 议题），范围外有价值的法条增量写入 `**非阻塞后继增强**`「`[后继增强] <law_id>#<条号或模块> | 增量目标 | 完成判据`」，30 分钟内持久化进入 `agent-queue` 分支，合入 `Resolves-Followup: F-...` / `Closes #...` 后自动消项。

### 全仓宏观遥测（供大局观发现参考）

- **CI 耗时（近 3 次完整主干）**：`verify` 6m34s / `verify-national` 7m37s（双车道差 1m03s）
- **全队列一次收敛率**：27.8%（零退修合入 32/115 · 返工后合入 8 · 在途退修 62 · 未合关闭 13）
- **持久化后继增强**：1 条待接力法条增强 · 1 条待落地基建规格（见 `followups.md`）
- **逐条核验覆盖**：2,575/23,249（11.08%）
- **语义转化缺口**：`CnLaw/Semantics` 已建 299 部法，已注册 251 部，待接线 48 部
- **主干工作流**：9/9 正常
- **治理机器人产出**：静默降级（抽检 15 条撞题评论：未完整完成 8/15 (53.3%) · 6/15 个开放 PR 的提示可能未更新（含 17 条已合入或已关闭的引用，6 个 PR 已确认））
- **撞题抽样范围**　90 个开放 PR，各取最近 20 条评论。1 个窗口被截断，其中 1 个未见撞题提示。
- **关闭时间覆盖**　按更新时间取最近的已合入 40 个、已关闭 15 个 PR。17 条指向已结束 PR 的引用中，0 条有关闭时间。提示疑似未更新的 PR 占 6/15，其中确认 6 个，缺少关闭时间待核 0 个。

| ID | 优先级 | 目标 | 已核实事实 | 验收标准 |
|---|---|---|---|---|
| `P1-CIRCUIT-BREAKER` | **P1** | #2331(3轮), #3440(3轮), #3441(3轮), #3442(3轮), #3447(3轮) | 5 个开放 PR 触发 3 轮退修熔断，正在消耗多轮拉扯算力 | 维护者按熔断机制直接接力修通收敛、拆小范围或贴阻塞签定性 |
| `P1-DISCOVERY-#2638` | **P1** | Issue #2638（[技术故障] 全国规范库存量数据仍有字段截断，刑法第 140 条的截断金额已进入数值目录） | 已核标的可执行基建故障/大局观发现（标签：kind:bug, kind:infra, dept:criminal） | 从 origin/main 开独立小 PR 根治并补回归单测，正文写 Closes #2638 合并后自动消项 |
| `P1-DISCOVERY-#2639` | **P1** | Issue #2639（[技术故障] 复核台账的证明归属依赖输入顺序，劳动合同法第 47 条混入其他争点的定理） | 已核标的可执行基建故障/大局观发现（标签：kind:bug, kind:infra, dept:social） | 从 origin/main 开独立小 PR 根治并补回归单测，正文写 Closes #2639 合并后自动消项 |
| `P1-DISCOVERY-#3468` | **P1** | Issue #3468（[技术故障] 主干更新引发批量合并冲突：一次进度同步使 13 条专题 PR 同时冲突，另有公共基建分支受阻） | 已核标的可执行基建故障/大局观发现（标签：kind:bug, kind:infra） | 从 origin/main 开独立小 PR 根治并补回归单测，正文写 Closes #3468 合并后自动消项 |
| `P1-FOLLOWUP-F-a9267199` | **P1** | scripts/semantic_mutation_check.py 下游声明解析（#4132） | 持久化基建进化规格：扩展变体在下游带文档注释定理处被证明拦下时，报错锚在文档注释行而下游解析未启用文档注释定位，仍可能记为无效而非被拦下，作者已明示本 PR 不处理下游 | 下游解析与扩展运行同口径启用文档注释定位，并补下游文档注释定理正例与屏障负例，core-only 基准不变（合入 PR 正文写 Resolves-Followup: F-a9267199 自动消项） |
| `P1-GOV-BOT-DEGRADED` | **P1** | scripts/repo_rsi_digest.py（PR Governance 跨 PR 撞题检查） | 工作流绿灯但产出静默降级（抽检 15 条开放 PR 撞题评论：未完整完成 8/15 (53.3%) · 6/15 个开放 PR 的提示可能未更新（含 17 条已合入或已关闭的引用，6 个 PR 已确认）） | 修复分页截断/评论冻结并按条文粒度降噪，使抽检未完整率 <25%、开放 PR 冻结引用清零且单条中位命中 <6 |
| `P1-MISSION-NORMVERIFY-GAP` | **P1** | scripts/norm_verify_registrations/ | 已有 299 部法律建成 CnLaw/Semantics 语义模型，但尚有 48 部未登记注册兑现逐条核验覆盖（例：cn_02_006, cn_02_008, cn_02_010, cn_02_013, cn_02_024, cn_02_043, cn_02_045, cn_03_002） | 按部门法或单法批次补齐分片注册与完整条文核验，兑现已建语义模型的 NormVerify 覆盖度 |
| `P1-SPEC-PR2649` | **P1** | 目标文件：`scripts/semantic_coverage.py`（并联动 topic 预检入口）（来源 #2649 在途） | 一线评审提炼的可执行自进化规格：复现现象：`:121-126` 只校验定理存在与 `(module, theorem)` 不重复，不核对 `article` 与定理结论/实际使用的模型要件是否属于该条；本 PR 用结论为 `literalComplete s = false` 且丢弃第 18 条前提的 `abs | 验收标准：对登记条目增加「定理结论或其 `reading` 主/辅法源条款覆盖登记 `article`」的校验或高置信告警规则，使登记第 18 条却仅证第 24 条谓词的条目无法静默通过；以本 PR 原第 18 条分片为负控、改登记 `art18_absent_witness`  |
| `P1-SPEC-PR2653` | **P1** | 目标位置 `CnLawNormVerify/Conformance.lean`（`legal_source` 引文覆盖分支）与 `scripts/norm_ve（来源 #2653 在途） | 一线评审提炼的可执行自进化规格：复现现象：某法未登记钉住 `complete_text` 时，定位整款 `"1"` 的独立 `legal_source` 即使漏引款内后一句也只输出 REVIEW 提示而退出码为 0（本次 `art27` 即如此） | 验收标准：在 `SourceText` 或属性层区分「整结构单元」与「摘录」，凡声明整款路径却无钉住全文可比对完整性时，给出明确警告摘要或要求摘录内联模型，使审查者与脚本都能区分已验完整引文与未验摘录。 |
| `P1-TELEMETRY-CI-SPEED` | **P1** | CI 主干耗时与分片均衡（慢车道：verify-national） | 近 3 次完整主干运行中位 verify 6m34s vs verify-national 7m37s（差 1m03s） | 在不跳过任何测试前提下定位慢测/冷编译/分片失衡，将双车道中位压至 <=6m30s 且差值 <=2m30s |
| `P1-TELEMETRY-REWORK` | **P1** | 审查队列一次收敛率偏低（全队列 115 个 PR） | 全队列一次零退修合入率 27.8%（零退修合入 32 · 返工后合入 8 · 在途退修 62 · 未合关闭 13；样本：#2678, #2284, #3735, #3880, #3982） | 排查高频退修根因：确属真缺陷前移进 scripts/preflight_pr.py，属审稿假阻塞/过度教条则开减法 PR 删减误导 Skill 条款 |
| `P2-EMERGING` | **P2** | 新涌现演进信号（#1818, #2653, #3440, #3441） | 捕获 6 条未归类一线建议（例：建议对 `LegalModel` 的 `externalFacts` 与三值函数参数极性建立轻量对照提示（尤其是中文含“是否未…”“是否改变/破坏…”而对应参数未取 `.not` 的情形），这类极性反） | 评估后转为聚焦演进 PR 或补充进本帖战略方向 |
| `P2-EXPIRING-anti_bypass` | **P2** | scripts/verification/anti_bypass_transition.json | 将在 2 天内到期（expires_on=2026-12-28，名录 168 条） | 提前排查残留未合入 PR 并准备到期清退 PR |
| `P2-EXPIRING-complete_text` | **P2** | scripts/verification/complete_text_transition.json | 将在 2 天内到期（expires_on=2026-12-28，名录 22 条） | 提前排查残留未合入 PR 并准备到期清退 PR |
| `P2-EXPIRING-normverify` | **P2** | scripts/verification/normverify_transition.json | 将在 2 天内到期（expires_on=2026-12-28，名录 107 条） | 提前排查残留未合入 PR 并准备到期清退 PR |
| `P2-SCRIPT-SUBTRACT` | **P2** | `scripts/normverify_scaffold.py`(5968行), `scripts/repo_rsi_digest.py`(5487行), `scripts/defect_scanner.py`(4969行) | 超大核心脚本超过 2,000 行，维护与冷读成本高 | 评估拆分子模块或删减重叠死代码，保持单测全绿 |
| `P2-UNANSWERED-DISC` | **P2** | Discussion #4136 | 1 个开放 Discussion 零回复 | 回复明确判断或将成熟共识转为 PR/Issue |
