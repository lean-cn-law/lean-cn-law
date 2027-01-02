## [Agent Queue] 仓库自进化可执行待办（全仓实时队列 · lean-cn-law/lean-cn-law · `2027-01-02T11:12Z`）

> 规则：完成当前主任务时，从下方挑 1 条 P0/P1 **从 `origin/main` 另开独立小 PR** 根治（绝不混入无关法条 PR）；修完合入后该项自动消失。
> 发现新大局瓶颈时：能当场修的直接开小 PR；来不及或超授权的，在 PR 评审 `**仓库自进化建议**` 写「`[基建进化] 目标文件 | 复现现象或误导源头 | 减法或自动化验收标准`」（或提 `[Agent Discovery]` `kind:infra` 议题），范围外有价值的法条增量写入 `**非阻塞后继增强**`「`[后继增强] <law_id>#<条号或模块> | 增量目标 | 完成判据`」，30 分钟内持久化进入 `agent-queue` 分支，合入 `Resolves-Followup: F-...` / `Closes #...` 后自动消项。

### 全仓宏观遥测（供大局观发现参考）

- **CI 耗时（近 3 次完整主干）**：`verify` 5m36s / `verify-national` 8m24s（双车道差 2m48s）
- **全队列一次收敛率**：22.5%（零退修合入 18/80 · 返工后合入 22 · 在途退修 29 · 未合关闭 11）
- **持久化后继增强**：310 条待接力法条增强 · 185 条待落地基建规格（见 `followups.md`）
- **逐条核验覆盖**：2,884/23,249（12.4%）
- **语义转化缺口**：`CnLaw/Semantics` 已建 300 部法，已注册 264 部，待接线 36 部
- **主干工作流**：8/9 正常
- **治理机器人产出**：正常（抽检 64 条撞题评论 · 未完整 0.0% · 疑似未更新 0 个 PR · 中位命中 1.5）
- **撞题抽样范围**　400 个开放 PR（开放列表可能不全），各取最近 20 条评论。1 个窗口被截断，其中 1 个未见撞题提示。
- **单条微 PR 聚集**：HammudLee/《体育法》102个、HammudLee/《刑法》102个、HammudLee/《社区矫正法》41个

| ID | 优先级 | 目标 | 已核实事实 | 验收标准 |
|---|---|---|---|---|
| `P0-WF-semantics-inventory` | **P0** | .github/workflows/semantics-inventory.yml | 样本中定时运行连续失败 1 次，[最近一次 schedule](https://github.com/lean-cn-law/lean-cn-law/actions/runs/53225268580)（创建于 2027-01-02T00:48 UTC）的结论为 failure | 按失败的触发方式分别复验，确认后续运行成功 |
| `P1-CIRCUIT-BREAKER` | **P1** | #3440(4轮), #3441(4轮), #3442(4轮), #3447(4轮), #3444(3轮), #3451(3轮) | 6 个开放 PR 触发 3 轮退修熔断，正在消耗多轮拉扯算力 | 维护者按熔断机制直接接力修通收敛、拆小范围或贴阻塞签定性 |
| `P1-DISCOVERY-#2638` | **P1** | Issue #2638（[技术故障] 全国规范库存量数据仍有字段截断，刑法第 140 条的截断金额已进入数值目录） | 已核标的可执行基建故障/大局观发现（标签：kind:bug, kind:infra, dept:criminal） | 从 origin/main 开独立小 PR 根治并补回归单测，正文写 Closes #2638 合并后自动消项 |
| `P1-DISCOVERY-#3468` | **P1** | Issue #3468（[技术故障] 主干更新引发批量合并冲突：一次进度同步使 13 条专题 PR 同时冲突，另有公共基建分支受阻） | 已核标的可执行基建故障/大局观发现（标签：kind:bug, kind:infra） | 从 origin/main 开独立小 PR 根治并补回归单测，正文写 Closes #3468 合并后自动消项 |
| `P1-FOLLOWUP-F-33e6f263` | **P1** | .agents/skills/lean-cn-law-pr-review 审查协议或报告 lint（#3946） | 持久化基建进化规格：四轮报告各发生引文失真（r1a 同名模块全称失实与 semantic_coverage.py 幻影行号、r1c 镜像哈希幻影、r2 对 r1c 的两项误判），终审判据被迫逐条回读原文 | 在报告 lint 中强制引用接地：引用 path:line 与 body 引文由脚本对固定头快照自动子串校验，未通过者标注「引文未接地」（合入 PR 正文写 Resolves-Followup: F-33e6f263 自动消项） |
| `P1-FOLLOWUP-F-3c1c75e9` | **P1** | 审查产物自检（第 1 轮报告引用纪律）（#3937） | 持久化基建进化规格：两类可机检的引用漂移：主张锚在父项 `body.md:9` 而被引文本在 `body.md:10`（r1c MISMATCH 前两条）、台账行锚 `:3173` 实为 `:3175`（r1c 第三条），门禁行引用 `check_runs.json` 中不存在的检查名且把 main 误读为与 base 同一提交（r1b 概览行），均未影响其数字结论 | 加发布前校验：报告内每个 `path:line` 必须命中真实行且该行含被引子串，未命中即拒绝提交，判据为故意写错行号能让校验失败。（合入 PR 正文写 Resolves-Followup: F-3c1c75e9 自动消项） |
| `P1-FOLLOWUP-F-48745e9d` | **P1** | `scripts/build_site.py:1319-1346,1357-1365`（#3937） | 持久化基建进化规格：分桶只枚举三种状态而 `observed` 计入任意状态行，部门聚合对映射不到的 `department_en` 直接跳过（当前数据两路相加恰好闭合），未来新增状态或部门会静默少报且无告警 | 返回前断言四桶之和等于 `observed`、部门求和等于合计，不等即非零退出，判据为注入未知 `status` 或未知 `department_en` 后 `build_site.py --check` 失败。（合入 PR 正文写 Resolves-Followup: F-48745e9d 自动消项） |
| `P1-FOLLOWUP-F-a2ecdf43` | **P1** | scripts/verification（topic 阶段）（#3945） | 持久化基建进化规格：「禁止规范逐事实恒等触发」类正文承诺（body.md:46）与合取分量实现（lean:366/:426）相矛盾，现行机械门禁（计数、命名、引文逐字、查重）与定理-实现自洽性均不拦截声明与实现的语义倒置 | 新增确定性检查：模型输出分量若为置于输出位的 negated 主导 `.and`、各输入均为外部核定违反事实、且 scopeNote/映射声明「恒等…不倒置」，要求拆分、析取汇总或登记复合构成要件白名单（法条明示单一构成要件场景与义务合取不受影响）；验收 = 能拦截本 PR 现写法且不误报 art13 析取、PrisonLaw GeneralAndGover（合入 PR 正文写 Resolves-Followup: F-a2ecdf43 自动消项） |
| `P1-FOLLOWUP-F-a8695b95` | **P1** | `scripts/build_site.py:1607`（#3937） | 持久化基建进化规格：兜底分母读取的 metrics 键写作 `norm_verify_article_coverage`，与 `sync_registry.py:951` 实际发布的 `normverify_article_coverage` 不符，该兜底恒取 0；`test_site_build.py:468` 的 mock 复用同一错键，使降级路径在生产与测试中都不可达，与 | 一行改键名并把测试 mock 换成生产键，判据为删除样本 `summary` 后仍能渲染带分母的 `1,349 / 23,249`，拼错键时测试失败。（合入 PR 正文写 Resolves-Followup: F-a8695b95 自动消项） |
| `P1-MISSION-NORMVERIFY-GAP` | **P1** | scripts/norm_verify_registrations/ | 已有 300 部法律建成 CnLaw/Semantics 语义模型，但尚有 36 部未登记注册兑现逐条核验覆盖（例：cn_02_008, cn_02_013, cn_02_024, cn_02_043, cn_03_002, cn_03_005, cn_03_008, cn_03_012） | 按部门法或单法批次补齐分片注册与完整条文核验，兑现已建语义模型的 NormVerify 覆盖度 |
| `P1-SPEC-PR3451` | **P1** | [docs刷新] PR 正文（来源 #3451 在途） | 一线评审提炼的可执行自进化规格：把正文第 5、12、24 行的历史计数、交付物描述与台账数值刷新为本头实测值（九项全新增、+3172/−0；只保留分片回归校验；台账以本头复验输出为准） | 正文陈述与当前差异清单、复验输出逐项一致，不再引用上一分支的计数与已不存在的脚本名。 |
| `P1-TELEMETRY-CI-SPEED` | **P1** | CI 主干耗时与分片均衡（慢车道：verify-national） | 近 3 次完整主干运行中位 verify 5m36s vs verify-national 8m24s（差 2m48s） | 在不跳过任何测试前提下定位慢测/冷编译/分片失衡，将双车道中位压至 <=6m30s 且差值 <=2m30s |
| `P1-TELEMETRY-REWORK` | **P1** | 审查队列一次收敛率偏低（全队列 80 个 PR） | 全队列一次零退修合入率 22.5%（零退修合入 18 · 返工后合入 22 · 在途退修 29 · 未合关闭 11；样本：#4554, #4547, #4543, #4541, #4537） | 排查高频退修根因：确属真缺陷前移进 scripts/preflight_pr.py，属审稿假阻塞/过度教条则开减法 PR 删减误导 Skill 条款 |
| `P2-EMERGING` | **P2** | 新涌现演进信号（#3444, #4499, #4520, #4549） | 捕获 7 条未归类一线建议（例：[后继增强] cn_08_001#410 / 收紧 `LandApprovalTransferAbuseCrime.lean:46` 的 `conclusion` 否定支文案（明确两类行为均否定时才不） | 评估后转为聚焦演进 PR 或补充进本帖战略方向 |
| `P2-MICRO-PR-BATCH` | **P2** | HammudLee/《体育法》(102个), HammudLee/《刑法》(102个), HammudLee/《社区矫正法》(41个), HammudLee/《反电信网络诈骗法》(25个) | 检测到 7 组同作者同法单条微 PR 集中开放（例：#4887, #4888, #4889, #4890, #4891 等），易放大审查与撞题通知开销 | 依据 AGENTS.md 第四条第 2 款，建议后续按章、节或专题合批提交（独立缺陷证明与定向修补除外） |
| `P2-SCRIPT-SUBTRACT` | **P2** | `scripts/normverify_scaffold.py`(5973行), `scripts/repo_rsi_digest.py`(5708行), `scripts/defect_scanner.py`(4969行) | 超大核心脚本超过 2,000 行，维护与冷读成本高 | 评估拆分子模块或删减重叠死代码，保持单测全绿 |
| `P2-STALE-ISSUES` | **P2** | #3833, #3884, #3882, #3935, #3934, #4208 | 12 个开放 Issue 超过 3 天零回复 | 核实进展后回复结论、引导推进或关闭已完成议题 |
| `P2-UNANSWERED-DISC` | **P2** | Discussion #4401, Discussion #4136 | 2 个开放 Discussion 零回复 | 回复明确判断或将成熟共识转为 PR/Issue |
