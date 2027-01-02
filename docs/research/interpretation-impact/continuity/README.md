# 旧结论还能用吗？从最小复核到证据连续性

[研究总览](../README.md) · [证明与反例](proofs.md) · [文书对照](cases.md) · [模块出处](modules.tsv) · [逐项公理](proofs.tsv)

同一份答复的两个事项，一个维持，一个撤销。把答复书编号当成唯一键，就无法分别处理。即使后来重新作出的答复与旧答复相同，旧凭据也可能已经中断。[周口复议决定的两个事项](cases.md)提供了前一个问题的实际例子。后一个问题用合成历史检验，未假定本案已经重作。

判断是否沿用，先定清要沿用的内容。处置、理由、出处和旧签认可以分开查。如果问题关心它们能否在同一事实下同时成立，就把整组作为一个目标。每一项分别找到相同答案，仍可能来自不同的事实组合。

## 七步研究放在同一条复核路径上

| 要作的决定 | 可以使用的结论 | 不能省略的条件 |
| --- | --- | --- |
| 哪些旧值必须重查 | [最小静态集合](lean/Core.lean)由所有无法安全保留的分量组成 | 旧资格有效、适用域非空、同一问题下每种可行状态均与旧值相符 |
| 例外套例外，能否只查结果 | [路径和结果的差额](lean/Gap.lean)随开头连续真位数增长 | 固定长度、全部布尔补全可行、每位收费相同 |
| 相关事实应先核哪一项 | [最优首问](lean/Choices.lean)和[两期共同约束](lean/Joint.lean)保留相关性 | 确定读数、允许的询问目录、非负整数费用、有限状态表 |
| 看不到未来时能保证多少 | [最坏额外费用](lean/Rent.lean)可精确求出 | 单次付费或一次买断的特定模型，资格持续有效 |
| 缩减事实表会不会放行错误方案 | [保留所有合格方案的判据](lean/FiniteGate.lean)检查查询读数和目标的联合覆盖 | 明确排除缩减后无解导致的空真，另核外部代表性 |
| 来源相关或被撤销后能否复用 | [多来源判据](lean/MasterTrace.lean)、[快速检查](lean/FastTrace.lean)分别刻画同报异答和等价检查 | 给定故障模型、足够的支持路径和完整的候选目录 |
| 来源图和撤销记录本身有缺口怎么办 | [联合判据](lean/Origin.lean)与[局部证书](lean/Trust.lean)允许只核决定性的证据 | 保留可行的图与历史配对，外部证成根、边、对象和时间范围 |

其中第 1 步的“最小”按集合包含关系衡量，第 3 步按最坏询问费用衡量，第 4 步与事先知道未来的方案比较。三种口径不能互换。没有可信的补全范围时保留未定。任何一项的通过都不自动产生人工签认。

## 复验

在仓库根目录使用 Lean 4.36.0、Python 3.12 和标准库运行，工具链须已就绪。

```sh
python3 -I -B docs/research/interpretation-impact/continuity/replay.py
```

1. [复验脚本](replay.py)按清单核对源码摘要，在临时目录编译 67 个模块。54 个模块随本目录提供，13 个直接取自前文。447 条具名定理位置含新增 344 条和原有 103 条。旧文件按清单给出的模块名载入，仅为原有 `Minimum` 加一行 `import Obs`，该模块的行号按加行后计。两份各自带有命令行入口的实验分组导入。
2. 逐条比对定理名称、行号和公理依赖。只接受 Lean 标准的 `propext`、`Quot.sound`、`Classical.choice` 或无公理。[证明体检查](InspectAll.lean)与[依赖检查](graphAll.py)另外针对最后一阶段及其依赖的 48 个模块、322 条声明，核验八处关键引用。按证明体追踪，可经过辅助定义，不将只出现于类型的引用计入。
3. [通知网格](Grid.lean)的 144 项结果逐项对照手工摘录的生效日、案例号和作用范围。[有限枚举](experiment.py)分别复算来源图、支持历史、联合故障、关系配对，并与[预期计数](expected.json)对照。真实文书的出处与人工解释须另核，脚本不联网，不计生产性能。

本目录沿用[先前的覆盖判据](../open/README.md)和[政府采购研究中的证明义务](../synthesis/README.md)。有限实验检验所列输入及反例，未证明现实解释全集、真实来源依赖图或全部撤销历史已被收齐。

## English summary

The reuse test fixes the question, checks eligibility, and compares the cached value with every feasible update. We distinguish the smallest set of components to reopen from the cheapest query strategy and the cost of making decisions online. Separate models cover nested exceptions, correlated observations and interrupted evidence. The final criterion tests whether two different answers could produce the same report across feasible histories and source graphs. Public decisions calibrate the scope of each event. Document authenticity, complete real-world histories and permission to reuse a human sign-off remain external obligations.
