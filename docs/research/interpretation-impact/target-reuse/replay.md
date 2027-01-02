# 离线复验与证据边界

[研究结论](README.md) · [数学条件](proofs.md) · [案例输入](cases.md) · [公理核对程序](audit.py)

## 用同一批输入重放

在含本目录的完整 Git 检出根目录运行。需要 Linux 或 WSL2 原生文件系统、已安装的 Lean 4.36.0、Python 3.10 以上和标准库。实测使用 Python 3.12。保留断言，勿使用 `-O`。脚本无需下载数据，也不会执行工作台、发出复核任务或覆盖检出中的文件。

```sh
python3 -I -B docs/research/interpretation-impact/target-reuse/replay.py
```

要看一份新生成的报告，在同一命令后加 `--show split53.tsv` 等参数。每次执行都在一次性目录从头重编，结束后删除这个临时目录。只查看反例时可直接读[53 条明细](split53.tsv)和[新增定理表](proofs.tsv)。

1. [入口](replay.py)按[固定清单](inputs/pins.json)从本次检出取五个上游模型和十个先前研究模块，逐个核对源码摘要。`Proof` 是[旧值复核定理](../targets/lean/Recheck.lean)的临时导入名，`Core` 来自[证据连续性](../continuity/lean/Core.lean)。另八个见[年龄影响实验](../impact/README.md)。有一项内容不符就停下。升级上游后应先逐条复审假设和适用域。
2. [构建程序](build.py)按依赖次序重编 37 个模块。五个命令模块用来执行实验。其余 32 个模块由 [Lean 环境检查](inputs/Inspect.template)读取类型、证明体和公理依赖。公开定理逐名对照 `#print axioms`，只允许 `propext`、`Classical.choice`、`Quot.sound`。依赖断言检查的是证明体上的可达性，不根据同一文件、同一引文或名字猜测影响。
3. [输入生成器](../impact/inputs/generate.py)复原年龄网格，[参照实现](../impact/reference.py)和[独立计算](independent.py)按同一顺序核对两版年龄值，并回查上一次重建的逐行表摘要。[三阶段试验](trials.py)先生成计划，锁定内容后分别调用增量和全算进程。枚举时同时核对目标、两端输入序号、旧值、新值与分支。选择器可以检查新事实，参考全算的答案不参与选择。
4. [缩小重算范围](narrow.py)只改行政和工伤两组的判据。重用原批全算输出，检查原计划的每个安全复制点都保留，新增复制点与全算相同。选择求值支路的次数不计入选择器本身做的工作。
5. [部分观察](partitions.py)、[位集合](words.py)、[合成撤销](revocations.py)和[案例](cases.py)各有独立的对照。最终汇合时按[预期摘要](expected.json)核对 21 份结果。压缩表按解压后的字节计算，`narrow.json` 仅核 `stats` 的规范化内容，另核两份变更明细。比较对象不含机器、耗时或临时目录。

## 怎样查回一个数字

| 问题 | `--show` 可选项 | 复核重点 |
|---|---|---|
| 定理有何依赖 | `audit.json`、`proofs.tsv`、`dependencies.tsv`、`roots.json` | 生成表包含新旧共 266 条，仓库只保留 136 条新增记录。表中路径按临时模块名给出，旧文件查固定清单 |
| 首版与改进后差多少 | `cross.json`、`narrow.json` | 先看六组的 `calls` 和 `copies`，只对 D、W 换用第二份表 |
| 单个目标能否沿用 | `plan.tsv.gz`、`inc.tsv.gz`、`ref.tsv.gz` | 前三列是目标和一对索引。其后依次为旧值及是否复制、输出及是否调用、全算新值。`reverse-plan.tsv.gz` 和 `reverse-inc.tsv.gz` 只含 D、W |
| 旧值排除后还缺什么 | `partial-review.json`、`anchors.tsv`、`split53.tsv` | 食品的五位按不合标准、生产者、经营者、经营者明知、标签例外排列，`?` 为未观察。探针从 0 编号。`wide`、`fixed` 每个数字表示一种联合值，0、1、2 对应 00、01、10。结果栏空串表示无相容状态，探针栏 `[]` 表示零次查询已足够，`-` 表示无域 |
| 何时一组测试仍漏检 | `regions.json`、`mask.tsv`、`decision-bits.tsv.gz` | 区分状态登记域完备、表内能否阻止误放、能否排除误拒 |
| 哪种撤销使异答重现 | `revocation.json`、`minimum-cuts.tsv` | 先核联合域和支持关系，五种来源结构仅为合成对照 |
| 真实案例能验证什么 | `cases.json` | 回放手工选择的输入。来源回执说明历史定位，不替代原文核查 |
| 工作台到底省了什么 | `timing.json` | 由两路各 12 次历史观测复算配对差。`twice_*` 保留中位数的两倍，以整数纳秒保存 |

## 怎样独立比对工程记录

[工程对照摘要](inputs/comparison.json)包含历史运行的版本、清单摘要、收件计数、成对计时及两张投影表的 SHA-256。完整工作台、临时选择器及原始运行目录没有打包。重放能证明本次生成的投影与这两个摘要相符，不能凭摘要反证历史接线正确或生产已启用。

- 5,248 条完整投影逐行保留地址、目标、旧状态位串、新状态位串、旧值、新值、代表新状态的单点位集合和动作。动作取 `copy` 或 `call:counterexample`。年龄目标用年龄判断和下游开关两位。食品目标用前述五位，生产者及经营者恰取一个。
- 1,233 条部分投影逐行保留目标、旧值、观察串、动作、可行状态位集合、可能输出串及无覆盖许可时的放行位。空域、仅旧值、新旧均可能、排除旧值分别对应 `hold:empty`、`copy`、`need:evidence`、`need:recompute`。最后一种动作仍须区分新解唯一与多解。
- 两份表分别将行数组按 Python 字典序排序，保留重复，以 `json.dumps(sorted(rows), ensure_ascii=True, separators=(",", ":")).encode()` 生成字节。函数见 [rows_hash](independent.py)。时间、原因标签、旧意见、来源和收件状态未参与这两个摘要。它们只作为历史记录报告，不能由两张表推出。
- 反向核对可将一份临时检出中的 `inputs/pins.json` 改动一位，或将 `split53.tsv` 中的某个多解改为单解。前者应在构建前被拒绝，后者应在生成表对比时被拒绝。保持原始研究资料和旧版文件不变。
