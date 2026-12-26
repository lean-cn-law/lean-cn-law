# 历史证明如何归并，怎样从源码复核

[研究入口](README.md) · [逐阶段回放](cases.md) · [内核证明](proofs.md) · [新增清单](SHA256SUMS)

## 哪些数字能相加

|对象|计量单位|处理结果|
|---|---|---|
|[R01–R63](../evidence/declarations.tsv)|历史登记 4,361 行|按来源、声明及行号定位 4,321 处。保留 40 个别名。|
|[S1–S7](targets.tsv)|按阶段分别为 94、123、188、159、306、468、568 行|1,906 次登记含多次沿用，归为 938 个名称。补入一个前置依赖和 `S7.Page` 的 12 项，共 951 处。`origins` 逐项保留阶段来源。|
|联合定位|5,272 处，共 7,136 次编译上下文展开|4,321 处 R 定理，S 有 832 处新增定理、109 处前置定理、10 处定义。**定理合计 5,262 处**。|
|[结构重复](duplicates.tsv)|33 组、67 个位置|32 个两元组和 1 个三元组。按结构只保留一个索引代表时可少计 34 项，得到 5,228 类。S 新增的 832 处在此口径下互无精确副本。|
|[保留项](distinct.tsv)|10 对同陈述、不同证明|继续保留各自的来源和证明。另两对只同类型的定义列入输出 `pairs.tsv`。|
|[通用内核](kernel.tsv)|81 个新增名称、92 处上下文记录|主定理 59、反例 4、适配实例 18。20 处无公理依赖，其余只依赖 `propext`、`Quot.sound`、`Classical.choice` 的子集。单列于上述历史分母之外。|

### 如何检验“同一证明”

1. [构造编译单元](audit/build_units.py)按各次导入、文件区间及名字恢复位置。不能把不同版本的同名常量放进一个搜索路径。R 的 454 个单元与 S 的 199 个单元分别生成对象。S 的 951 个登记目标逐项检查公理，157 个不依赖公理。
2. [读取表达式](audit/Walk.lean)时区分类型、值和附加结构引用。保留变量下标、宇宙、常量名、绑定方式、投影及归纳结构，忽略局部变量拼写和附注。此工具仅用于读环境。它的递归遍历不充当数学证明。
3. [提取摘要](audit/scan.py)后，[分组器](audit/join.py)用类型、证明体及常量形状作初分，再将被调用常量的名字、类别及其所属组一并纳入，直到分区稳定。固定的 Lean、Init、Std 属于共同外部环境。每个登记位置按它实际出现的**全部上下文**比较。该统计依赖工具链、表达式表示和摘要，不能据此判定一般逻辑等价或各作者贡献的独立性。
4. 30 处在不同环境有结构差异。其中 13 处只见证明结构变化，17 处连类型依赖闭包也不同。举例说，[五值判据](kernel/Route637.lean)和[适配模板](kernel/Adapter.in)在案例 189 的 9 个历史环境中分别证明输出对应、标签映射单射。18 个实例展示了两个模板的复用，结构计数不因额外的行为证明而改写。

`duplicates.tsv` 的 `file` 采用历史逻辑路径。`early/` 对应 [rounds/lean](../rounds/lean)，其余 R 本地路径从 [evidence/lean](../evidence/lean) 定位。S 通过 [modules.tsv](modules.tsv) 定位。两个根本不同的命题即使同名也不会仅凭名字合并。以同结构但异名的 [R25](../rounds/lean/25/Transfer.lean#L65) 和 [R31](../rounds/lean/31/Family.lean#L45) 为例，各自的使用场景仍可回查。

### 哪些旧证明真正被调用

[依赖核对](audit/connect.py)保留原图和更正两个端点。原图 2,932 条关系中，2,797 条直接找回，132 条经辅助常量找回。[更正表](corrections.tsv)将 3 条从 R15 发出的边由 R16 的同名副本指回 R15 实际编译的 `Observation.certIff`。更正后 2,906 条按源码定位，26 条靠同名同闭包副本关联。原历史图没有被覆盖。

联合图沿证明体跟到下一个登记位置，共 5,803 条关系，包含 5,333 条直接关系。按定位方式分，5,726 条对应源对象，63 条为同域副本、14 条为异域副本。后两种只供查询。判断实调时沿原编译常量走，不把相似副本当作一次调用。

|起点|S1|S2|S3|S4|S5|S6|S7|全部起点合并|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|各期新增定理位置|69|96|167|132|131|129|108|832|
|从这些起点能到达、与 R 同名同结构的常量|0|0|0|25|7|4|1|25|

S 环境内有 119 个这样的 R 对应常量，仅 9 个还同时列入 S 终表。这个 119 与 S 终表中的 119 个前置位置是两个集合。新内核可追到 62 个旧登记位置。`targets.tsv` 中 `loaded` 只表示可加载，带箭头的路径或自身名字记录从指定 S7 根可达的 145 个目标。各阶段可达数有交集。

## 怎样运行

使用 Python 3.11+。从本 PR 检出，在仓库根目录执行。只回放输入时无需 Lean。开启 `--proofs` 时还需 Linux 或 WSL2 的原生文件系统、Lean 4.36.0、`leanc` 和可工作的 C 编译器。脚本本身不下载法律原件，也不安装依赖。首次使用前请自行核对来源与清单。文件摘要只能检验字节一致。

~~~sh
here=docs/research/interpretation-impact/synthesis
python3 -I -B "$here/verify.py"
~~~

**完整检查。** 源码从工作区或本地 Git 对象读取，逐件核对 [79 个前置文件](sources.tsv)。两个版本的 `Organization.lean` 不同，S 还需 `MethodGroundsEvidence.lean`。完整仓库已有下列对象时可直接执行最后一条。浅克隆缺少对象时，可先从官方仓库取得对应提交。

~~~sh
git fetch --no-tags https://github.com/lean-cn-law/lean-cn-law.git 61becec959dd35d911d13497f4f50eb1cc30fe45
git fetch --no-tags https://github.com/lean-cn-law/lean-cn-law.git 1a9b01675ac97c30cf56b7ec89382df30d3f6bff
python3 -I -B "$here/verify.py" --proofs --jobs 4
~~~

也可以追加 `--r-root /path/to/old-checkout --s-root /path/to/procurement-checkout`，分别指定含 `CnLaw/` 的已验证快照。可只指定一边。显式根有缺失或摘要不符会终止，不能用当前主干静默替换。R 的旧公开稿固定为 [df9ca26](https://github.com/zaenzhang/lean-cn-law/tree/df9ca26a5e55ff30454f11759729020562f2ebad/docs/research/interpretation-impact) 下的两个冻结目录。S 的固定输入按以下方式还原。

- 69 个仓库前置模块只记定位与摘要，11 个同字节源文件直接引用 R。`Bases47` 和 `Prior48` 由 R 的 7 个原文件按序组成。两份纯公理查询模块由[查询序列](queries.json)和目标索引重建。115 个其余源文件保留在 [lean](lean)。S1 与另一模块重名的 `Witness` 已在汇编版中改为 `SeriesWitnessS1`，相应导入随之调整。
- [复验入口](verify.py)将 199 个 S 单元全部按摘要核齐，分别重编 R、S。随后核对证明图和公理，编译通用内核、模板实例与有限对照。独立输入与期望表在 [data](data)。两组生成的 Lean 检查先验字节，再由 Lean 运行。仅第一条快验命令不会编译它们。
- 在任一模式追加 `--output ../review-output` 可保留输出。要求路径尚不存在且位于仓库之外。未指定时使用临时目录。请从可信的干净检出运行，保留 Python 断言。

|输出，相对于新目录|可检查的内容|
|---|---|
|`result/menus/series.json`、`questions.json`、`runs.json`|校准计数、核查费用、旧新行与必要反例|
|`result/guards/intervals.json`、`negative.json`|名册区间、每种退出假设、反例和费用|
|`result/audit/positions.tsv`、`instances.tsv`、`pairs.tsv`|定位、编译环境和同结构分组|
|`result/audit/value-edges.tsv`、`type-edges.tsv`|证明体关系和类型关系，分列|
|`result/links/historical-corrected.tsv`、`stage-reach.tsv`、`kernel-paths.tsv`|旧图更正、各阶段实际可达关系、新内核与旧命题的路径|
|`result/procurement-axioms.json`、`result/proofs/names.tsv`、`result/guardProofs/names.tsv`|采购登记目标和新增内核的逐项公理|
|[A05 → A06](a06/README.md) 的 `result/a06/`|逐组合结果、阶段差异、配对耗时复算。证明模式另核本次 49 项、与旧内核的调用关系和 112 个输出。与历史结构表分列。|

### 复用中的三项教训

- 从同一套完整输出投影多个观察量。只查通过位会遗漏触发变化，逐个输出各找一位见证也不能推出整组见证存在。
- 缺编号要先查原始名册。缺证时扩大可能范围，给出有条件的上界，不能自行推断材料已退出。
- 只有允许全部子方案且完整性等前提成立时才沿用按行最小性的结论。若只接受捆绑方案，或者取得退出凭证另有成本，应按新的菜单重新比较。

复验覆盖本目录列明的输入和命题。未复演早期各次取证、检索、性能测试或署名环节。图审计也不证明自然语言条件无共同遗漏。维护业务系统或作法律复核时，仍须分别核对原件、版次和准入依据。
