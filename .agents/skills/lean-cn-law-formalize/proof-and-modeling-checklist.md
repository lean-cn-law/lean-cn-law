# 形式化建模与证明自查清单（作者侧前移指南）

> **何时阅读**：编写或修改 `CnLaw/Semantics/`、`CnLaw/Findings/` 语义模型、映射分片或修复退回项时阅读。
> 与独立审查轨同源（[Track K](../lean-cn-law-pr-review/tracks/lean.md#按输出寻找可区分的反模型)、[三态证明何时足够](../lean-cn-law-pr-review/tracks/lean.md#三态证明何时足够)、[Track S](../lean-cn-law-pr-review/tracks/semantics.md#语义忠实度如何判定)）；细微差异以审查轨原文为准。

## 一、三值逻辑（`FactStatus`）完整刻画与强克莱尼口径

使用 `FactStatus`（`.established` / `.negated` / `.undetermined`）时，先核对法条、接口承诺及下游如何处置各状态。若明确排除和待核会导致不同处理，或涉及项目要求另证的边界，须对适用域内的全部输入刻画这种区别；仅承诺筛出肯定项且其余无需区分时，肯定充要即可。不得删减分支来缩小承诺。

### 1. 为什么肯定充要不能区分待核和否定？
把可达分支从 `.undetermined` 改为 `.negated`，只从输入定义的 `P x` 仍满足 `f x = .established ↔ P x`，但调用方可能从要求补证改为直接拒绝。

### 2. 怎样完整刻画三态？
可复用覆盖同一输入域和输出的等强证明，或任选其一：
- **双充要定理**：同时证明 `f x = .established ↔ <独立肯定判据>` 与 `f x = .negated ↔ <独立否定判据>`（三值穷尽自动推出 `.undetermined`，可按需补显式引理）。
- **完整返回值等式**：证明 `f x = <独立写出的目标三值表达式>`，一次锁死三态逻辑。
小规模组合可用 `cases ... <;> decide`；复合规则复用 [`CnLaw/Kernel/Organization.lean`](../../../CnLaw/Kernel/Organization.lean) 的组合函数与引理。

### 3. 强克莱尼三值语义的文档表述防呆
`FactStatus.and` / `.or` 采用强克莱尼逻辑（非“任一未定即整体未定”）：
- **`and`**：任一 `.negated` 则整体 `.negated`（即使另一项 `.undetermined`）；全 `.established` 才为 `.established`；其余 `.undetermined`。
- **`or`**：任一 `.established` 则整体 `.established`（即使另一项 `.undetermined`）；全 `.negated` 才为 `.negated`；其余 `.undetermined`。
请把混合状态追到最终输出：固定一项待核，改变另一项（合取中变否定、析取中变肯定）应改变结果；另有适用范围或优先分支时继续核对调用方实际返回值。

## 二、多分量输出（元组、结构体、列表）逐分量锁死

1. **禁止只锁首分量或全同单点算例**：三个全同算例无法拦截“分量复制”或“互换分量”。
2. **逐分量核对独立后果**：对每个独立后果给出输入条件下的全称刻画（`FactStatus` 须兼顾肯定与否定）或等强整体等式；同一组可达事实下让可能错接的两项取不同值（始终相同须说明推导依据）。
3. **禁止用函数输出回填前提**：避免 `h : (f x).1 = .established → ...` 造成空真，触发条件须从原始输入独立写出。
4. **逐项检查条件和分支**：合取固定其余为真、析取固定其余为假，单改目标项；优先分支先让前序分支未命中；一般规则与例外冲突按法源核对优先关系；不可达组合须说明排除约束。
5. **定量边界须有独立依据**：含法定金额、比例或天数门槛时，须有字面常量锚定的边界定理，禁止仅证单调性或上限之比。

## 三、法条建模六大高频语义误区（先对照再编码）

动手前先从官方原文列出“谁在什么条件下，可以/应当/不得做什么、有何例外与后果”，排查六类失真：
1. **混淆“义务产生”与“已履行”**：收到申请即触发审查义务（不以符合条件为前提）；已履行不等于未产生，未触发不等于未履行，须分字段/分输出建模。
2. **开放列举硬编码为封闭合取**：遇“下列情形之一……其他情形”或“……等”，复用 `CnLaw/Semantics/Shared/OpenEnumeration.lean`，保留兜底分支。
3. **遗漏前置条件、因果或跨条但书**：核查前款、总则与“除本法另有规定外”，勿漏“造成损失”“情节严重”“经批准”等要件。
4. **互斥身份建成多个 `Bool`**：互斥角色/阶段用 `inductive` 枚举，杜绝脏输入污染反例。
5. **误标留白或防御性过度抽象（假阴性）**：诚实区分技术瑕疵、解释空白与有意留白。凡法条明文载有日数/月年期限、年龄、金额、倍数、百分比或表决比例，**严禁全盘外包成不透明 `FactStatus` 开关**（`check_time_period_hygiene.py` 仅禁公历月/年固定天数近似；新增模型须过 `check_anti_false_negative.py --check-topic --base origin/main`）。建模前查 `article_dedup_index.py --lookup <law_id> [条号]`，真冲突用 `Interpretation.DisagreeOn` 或反例定理显性证成。
6. **施行版本与条款定位失准**：核对 `corpus/` 通过/公布/施行日及修正版次，区分“条、款、项、目”，勿混用旧版司法解释条号。

## 四、金额、比例、期间与防御性校验

- **金额**：统一整数分（`Nat`/`Int`，命名以 `Fen` 结尾），禁浮点，防丢 `1` 分边界（如 `1999.99` 元与 `2000.00` 元）。
- **比例**：正分母一律交叉相乘（`a * d < b * c`）防整数除法截断，显式处理零分母与空集合。
- **公历自然月/年期间**：优先导入 [`CnLaw/Kernel/TimePeriod.lean`](../../../CnLaw/Kernel/TimePeriod.lean)，禁静默硬编码 `90`/`180`/`365`/`730`/`1095`/`1825` 天近似；核对“满/以内/以下/以上”与“超过/不满”的 `±1` 日端点。
- **失败关闭（Fail-Closed）**：返回 `Option` 的函数拦截负金额、日期倒置、非法份数与零分母并返回 `none`，补齐 `none` 与临界点全称定理。

## 五、映射分片头部、条文登记与文档一致性

1. **精确模块与命名空间头**：中文 `docs/mapping/<dept>/<topic>.md` 写 `模块 CnLaw.Semantics.<Dept>.<Topic>.<Module>，命名空间 <ActualNamespace>`；英文 `docs/en/mapping/<dept>/<topic>.md` 写 `Module ..., namespace ...`（与实际 `namespace` 及公开 `theorem` 名逐字一致）。
2. **中英文映射与覆盖分片三处同步**：对称更新中英文分片，用同一组正反输入比对主体、合取/析取、例外、义务强度、单位与端点（防待核写成否定、有条件写成无条件）；`data/semantic_coverage/<topic>.json` 的 `module`/`theorem` 须真实存在且不与主干重复登记同法同条；中文面向法律人的正文不裸露英文代码枚举。
3. **专题核验必带 `--base`**：运行 `python scripts/verify_all.py --stage topic --base origin/main`（含 `repo_layout.py --check`）。

## 六、提交 PR 前对抗自攻三问与一键预检

提 Ready 前先自问：① **待核会不会被当成否定？**（单改 `.undetermined`→`.negated`，哪些可达输入会改变处理，哪条定理排除？）② **哪些条件或输出可能漏掉？**（删条件、跳分支、换分量、改端点）③ **法条忠实与共同遗漏**：抛开代码只看原文，改哪一个事实应改变结果？函数和定理是否共同漏掉？

变更提交至本地 `HEAD` 后运行统一预检 [`scripts/preflight_pr.py`](../../../scripts/preflight_pr.py)（`origin/main` 可换为 PR 基线）：
```sh
python scripts/preflight_pr.py --base origin/main
python scripts/preflight_pr.py --base origin/main --pr-body-file pr_body.md  # 同步冷读清洗 PR 正文
python scripts/preflight_pr.py --base origin/main --fast --skip-mutation    # 迭代快速模式
```
- **留给复审者的可复验材料**：可加 `--json-out <仓库外路径>`；在 PR 原证据行注明基线/被测提交、命令与范围、正常对照、反例、变异位置与存活原因、双语行号与未比部分（省略标注单位来源、适用对象、分母与档位）；修订后沿用编号标注复跑项，勿重复贴整份日志（见[复审复用](../lean-cn-law-pr-review/protocol.md#复用作者自审材料)）。
- **可选三路交叉核对**（默认预检不调模型；仅在获准外发时传受信任适配器，勿执行投稿脚本）：
  ```bash
  python /trusted/scripts/semantic_crosscheck.py --base origin/main --role author \
    --adapter /trusted/scripts/semantic_codex_adapter.py --out ../author
  python scripts/preflight_pr.py --base origin/main --fast --semantic-evidence ../author/evidence.json
  ```
  按 `docs/{,en/}mapping/**/*.md` 与 `CnLaw/Semantics/**/*.lean` 隔离提取三路全文并配对（v3 `evidence.json`；旧版须重生成，失效证据致重放失败），核对 `cases` 同输入差异与 `pending` 未核项：优先看 `question`/`kind`，范围/证据差异、回答形式不符与未说明有符号输入的负值分离均转待核（禁默认非负假设核销）；标量按分/有理数核，强 Kleene 原子最多 6 个，逐条核引文与三路共同遗漏，结果仅供定位。
- **存活变异与严格模式**：优先抽查待核改否定并复编直接下游。对 `SURVIVED` 先找改写公开输出的可达输入再查已有证明；偏离法源则修规则，漏承诺则补约束，等价/不可达/已有覆盖则说明依据。无有效样本或存活时默认警告（失败/缺失报错），加 `--fail-on-survived` 返回非零。单模块与映射核查命令见：
  ```sh
  python scripts/semantic_mutation_check.py --file CnLaw/Semantics/<Dept>/<Topic>/<Module>.lean --check-downstream --fail-on-survived
  python scripts/theorem_map_build.py --check-topic --base origin/main
  ```
  详见 [`docs/semantic-mutation-testing.md`](../../../docs/semantic-mutation-testing.md) 与[形式化与工程主指南](SKILL.md)。

## 七、作者与审稿对等的八类对抗自攻矩阵与批量甜点

| 改动类型 | 作者送审前必做对抗自攻（与独立审查完全对等） |
|---|---|
| **法条语义与语料** | 核对官方施行版次与条款项号、日期先后（发出日 `<=` 收到日），区分具备履行能力与已履行，删一项必要条件验漏拦 |
| **数学证明与 NormVerify** | 本地跑通 `preflight_pr.py --base origin/main`（含 `build_norm_verify.py --report --coverage-base` 诊断清零、版别键一致、`mapped == material`）与 `--fail-on-survived` |
| **法律发现与缺陷** | 检索配套司法解释、行政法规与例外但书，给可达反例与相邻无冲突对照，勿把留白误标瑕疵 |
| **通用内核与架构** | 构造下游应区分的两个输入验未合并，沿至少一个真实调用方核对迁移前后行为 |
| **工程脚本与自动化** | 补负面输入与隔离回归：缺键、重复键、截断分页、错版输入，以及保留/全局路径归属碰撞（冲突时零写入非零退出） |
| **路线图、报告与审计文档** | 稳定方法论与动态数字分离（`ROADMAP.md`/`AGENTS.md` 不硬编码易漂移存量，动态数指 `STATUS.md`）；精确数须固定提交并说明去重/交集/非纯数字键 |
| **对外门面与宣传页** | 核对核心事实可追溯、中英对称、无内部黑话（标准见 [`lean-cn-law-clear-writing`](../lean-cn-law-clear-writing/SKILL.md)） |
| **治理、规则与 Skill** | 反查与 `AGENTS.md`/`decisions.md`/`SKILL.md`/单测零矛盾，核验 `test_human_readability.py` 与入口 160 行预算 |

**One-Shot 批量甜点原则**：单法建模或 `NormVerify` 接入推荐 **1 部法律或 1–2 个相邻章**（约 15–50 条）；将 4–5 部无关法律或 130+ 条文塞进单 PR 会放大边角缺陷与返工（超阈值时 `preflight_pr.py` 主动预警拆批）。
