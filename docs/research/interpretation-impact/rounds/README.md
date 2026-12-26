# 多种解释能否解释同一组事实？第 1–36 轮证明与实验

[第 1–63 轮统一入口](../evidence/README.md) · [第 37–63 轮](../evidence/guide.md) · [回到跟踪稿](../tracking.md) · [讨论中的研究小结](https://github.com/lean-cn-law/lean-cn-law/discussions/2534#discussioncomment-20523295) · [上游代码、贡献与参考文献](sources.md)

假设一套模型只有两种读法，一种每题都答“是”，另一种每题都答“否”。拿两道题分别查，“先否后是”每题都能找到解释。要求同一读法答完两题，才发现模型里缺了这种行为。后续实验把这个问题扩展到同一份材料、不同版本和多层例外，也保留了结论相同但依据已变的反例。

## 先试第 36 轮

在仓库根目录运行。需要 Python 3.10 或更新版本。完整复验还需要 `lean` 命令可用，版本与仓库的 [lean-toolchain](../../../../lean-toolchain) 一致（4.36.0）。准备好工具链后可离线运行，只用 Python 标准库和 Lean 自带库。

```sh
python3 -B docs/research/interpretation-impact/rounds/verify.py --round 36
```

这次有五个候选，任意子集都可作为一个待识别的集合，共 32 种。问“是否存在同一个候选同时满足这些回答”，一问里能放几个条件，称作单问宽度。看输出里的三个数 **17、30、32**。宽度上限依次取 1、2、3 时，分别能把 32 种集合区分成这么多类。若只问正向蕴含关系，能区分 23 类。

[具体证明](lean/36/TortProof.lean)还给出另一个界。宽度足够时，在回答真实、每次只答是或否的前提下，最坏要问 5 次。少于 5 次无法区分 32 种集合，能分别单独识别五个候选时问 5 次足够。这两个数只适用于这里给定的候选及提问方式。

## 复验全部或单独追查

```sh
cd docs/research/interpretation-impact/rounds
python3 -B verify.py
python3 -B verify.py --only experiments
python3 -B verify.py --only proofs --round 36
python3 -B verify.py --emit 36-03 | lean -j1 --stdin
```

第一条 Python 命令跑全部。后面三条分别只算有限实验、只验一轮证明、把一个编译单元交给 Lean 直接查阅。可以用 `--jobs 1` 降低内存占用，默认同时运行两个 Lean 进程。全量成功时应见 `PASS finite experiments: 36 rounds` 和 `PASS Lean: 95 units`。输入、计算或审计不符时程序以非零状态退出。

- [输入校验表](SHA256SUMS)覆盖本目录的 Python、Lean 和 JSON 文件。用 Git 检出时请保留 LF 行尾。它用于发现输入改变，不证明原始资料正确。
- [编译清单](plan.json)列出每轮每个单元依次使用的片段。编号 `36-03` 表示第 36 轮第三组。部分片段共用前面轮次的定义，需要按清单拼接。第 1 轮是问题分析，单独复算第 1 轮会连同第 2 轮的形式化一起检查。第 28–30 轮共用源码目录。
- [复验脚本](verify.py)重新执行 Lean，逐项检查 `#print axioms` 的回执。只允许 `propext`、`Classical.choice`、`Quot.sound` 或无公理依赖。再与[复验基线](expected.json)中的审计条数、其他信息条数及完整名称和输出摘要比较。95 个单元会重复引入一些证明，不能把审计条数相加当作新定理数。
- [第 1–15 轮](early/README.md)、[第 16–26 轮](middle/README.md)、[第 27–36 轮](late/README.md)各自列出实验输入、计算方法、预期读数和限制。每轮选取可公开重建的有限实验或反例。涉及代码改写、补验或只取部分样本的地方，以分组说明为准。第 8 轮的 `Cross.lean` 用 `ite_eq_left` 替换已弃用的 `if_pos`，命题不变。

## 每轮从哪里读

下表每轮选一处证明入口和一个可运行的实验。证明和实验可以检验同一问题的不同侧面。单击实验名可读输入和断言，也可用 `--round 轮号` 执行。模型内的全称结论以 Lean 命题列出的前提为限。

| 轮次 | 证明入口 | 代表实验 |
|---|---|---|
| 01 | [各题都能答对，能否由同一解释答完](lean/02/Recovery.lean#L33) | [r01](early/run.py#L13) |
| 02 | [两个条件同时满足才看得出分歧](lean/02/Recovery.lean#L42) | [r02](early/run.py#L24) |
| 03 | [一条依据失效后何时应复核](lean/03/Rebuttal.lean#L195) | [r03](early/run.py#L46) |
| 04 | [从空集迭代到稳定的最坏轮数](lean/04/FiniteGrounded.lean#L280) | [r04](early/run.py#L79) |
| 05 | [三个目标两两兼容却不能共存](lean/05/Complete.lean#L362) | [r05](early/run.py#L103) |
| 06 | [有效且不存在相反结果时，判断稳健](lean/06/Robust.lean#L124) | [r06](early/run.py#L114) |
| 07 | [删除一个候选需要两题才能检出](lean/07/Matrix.lean#L37) | [r07](early/run.py#L150) |
| 08 | [按字段取代表，何时保留同一解释](lean/08/Effective.lean#L112) | [r08](early/run.py#L168) |
| 09 | [稀疏可行域中的双门槛比较](lean/09/Intervals.lean#L84) | [r09](early/run.py#L190) |
| 10 | [多个切点需要多少个代表](lean/10/Cells.lean#L148) | [r10](early/run.py#L211) |
| 11 | [交换两组优先规则会改变什么](lean/11/Priority.lean#L36) | [r11](early/run.py#L233) |
| 12 | [严格分层下逐层核验的最小范围](lean/12/Flow.lean#L124) | [r12](early/run.py#L262) |
| 13 | [单调循环从局部空集重新计算](lean/13/Restart.lean#L70) | [r13](early/run.py#L295) |
| 14 | [约束放宽后出现旧解以外的见证](lean/14/Join.lean#L88) | [r14](early/run.py#L320) |
| 15 | [不可再删的方案仍可能更贵](lean/15/Ask.lean#L61) | [r15](early/run.py#L352) |
| 16 | [有限候选遗漏的联合反例](lean/16/Panel.lean#L10) | [r16](middle/run.py#L33) |
| 17 | [从极小支持组合判断解释能否准入](lean/17/Minimal.lean#L29) | [r17](middle/run.py#L48) |
| 18 | [在正向特征语言中判断可能性](lean/18/Frontier.lean#L27) | [r18](middle/run.py#L73) |
| 19 | [充分字段必须区分所有异答对](lean/19/Cover.lean#L21) | [r19](middle/run.py#L87) |
| 20 | [有限答案词表稳定收敛的条件](lean/20/Tight.lean#L11) | [r20](middle/run.py#L106) |
| 21 | [逐行拼接与固定读法的差距](lean/21/Score.lean#L91) | [r21](middle/run.py#L124) |
| 22 | [多条路径共同遗漏的检出条件](lean/22/Projection.lean#L26) | [r22](middle/run.py#L145) |
| 23 | [用选定字段确定目标的充要条件](lean/23/Bridge.lean#L32) | [r23](middle/run.py#L192) |
| 24 | [跨版行为缺失的有限反例](lean/24/Trace.lean#L11) | [r24](middle/run.py#L202) |
| 25 | [遗漏别名造成错误的失效判断](lean/25/Alias.lean#L36) | [r25](middle/run.py#L221) |
| 26 | [在给定名册和事实代表上找全极小承接组](lean/26/Search.lean#L103) | [r26](middle/run.py#L248) |
| 27 | [各路分别丢失全部支持的条件](lean/27/Joint.lean#L37) | [r27](late/run.py#L30) |
| 28 | [共享中间量如何保留整体约束](lean/28/Chain.lean#L29) | [r28](late/run.py#L45) |
| 29 | [在可选清单中取最低成本的反证](lean/28/Search.lean#L42) | [r29](late/run.py#L67) |
| 30 | [累积有限公式下单个查询的最终稳定性](lean/28/Formula.lean#L42) | [r30](late/run.py#L91) |
| 31 | [从可数观察中取有限区分依据](lean/31/Twin.lean#L69) | [r31](late/run.py#L112) |
| 32 | [从标注树归纳局部语法的精确条件](lean/32/Induce.lean#L96) | [r32](late/run.py#L128) |
| 33 | [保留原路由时还要保留哪三个字段](lean/33/Minimum.lean#L57) | [r33](late/run.py#L142) |
| 34 | [在同一事实下比较两种例外作用域](lean/34/Audit.lean#L12) | [r34](late/run.py#L165) |
| 35 | [三个嵌套例外的五种解析](lean/35/Converse.lean#L3) | [r35](late/run.py#L181) |
| 36 | [五个候选的单问宽度与最坏问题数](lean/36/TortProof.lean#L97) | [r36](late/run.py#L203) |

## 怎样理解结果

M4 要核对每个事实、解释和法源的对应关系。M5 要求同一个可行事实和同一读法能支持整组回答。M6 对结论、理由及来源分别检查能否沿用。比如第 30 轮证明了给定形式体系下固定问题最终会稳定，但有限次结果不变仍不足以断言后续条件不会改变它。

这些复验覆盖公开整理的证明和代表性计算。历史取材、人工法源标注、所有开发失败轮次、外部求解器交叉核对及原始运行环境没有随包重放。公开案例仅作已见材料校准。未开放的评测材料未纳入。通过这些检查不构成对自然语言全部合法解释的穷尽、法学签认或工程接入验收。
