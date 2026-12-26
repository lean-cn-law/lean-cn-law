# 怎样发现判断目标的遗漏，哪些旧判断还能复用

[研究总入口](../README.md) · [既有数学内核](../synthesis/proofs.md) · [输入范围](domains.md) · [复验入口](replay.py) · [预期与摘要](data/expected.json)

同一个观察值下，两个可行输入会不会给出不同的目标答案？若会，找出最小反例。若不会，还要检查实现是否答对，以及参照目标本身有没有漏问。这里用行政、食品、工伤、劳动和刑期等不同模型检验同一套条件。某一专题的结果只在其给定范围内成立。

**Research scope.** We test whether observations determine a specified target, whether the computed answer agrees with it, and whether a second source exposes a missing question. The finite checks do not certify legal completeness. The text experiments keep requests, their polarity and substantive dispositions separate.

## 复验

在本 PR 的 LF 检出根目录，使用已装好 Lean 4.36.0 的 Linux 环境与 Python 3.11 或更高版本。无需联网或额外 Python 包。保留断言，勿用 `-O`。

```sh
python3 -I -B docs/research/interpretation-impact/targets/replay.py
```

程序比对[本目录清单](SHA256SUMS)、既有证明和[六份模型文件](data/models.json)的完整字节摘要。模型版本漂移时先停下复核，再决定是否改取证范围。脚本只在临时目录拼装所列定义、生成命题并重编。保留旧档案，直接取用[第 35 轮词法](../rounds/lean/35/Lex.lean)、[分析树](../rounds/lean/35/Forest.lean)与[第 61 轮](../evidence/lean/61/Chain61.lean)。后者只在临时副本追加公理查询。

成功时输出 `Theorems 259 including R35/R61 30 and generated 72`。共 157 项随本目录提供的定理、72 项表上生成的命题和 30 项既有依赖。按名称核对每项的公理输出，仅接受标准白名单。**这是本次复验的声明数**，同一原理的实例和重用项都包含在内。模型切片不等于所在模块的完整构建。本包不运行线上复核，也不签发复用许可。

## 一　先固定目标，再找最小反例

设可行输入为 W，观察为 k，外部目标为 t。若任意两个可行输入满足 k(x) = k(y) 时都有 t(x) = t(y)，则在已出现的观察值上可以一致地还原 t。反之，给出一对同键异答的输入即可否定充分性。即使 k 足够，某个具体实现也可能算错。未知覆盖范围、没有外部目标或无可行输入，均单列。

|要验的问题|可复查的证明或计算|反例和边界|
|---|---|---|
|能否按缩减键把两项成立合成共同成立|[Key.all_tests、fixed](lean/Key.lean) 和[有限对照](checks/roles.py)|对任意两种检验都成立，当且仅当键在域内单射。固定检验可只证其中一项在同键可行行间保持。三项各有支持的两配置假设中，27 种分配仅 15 种有共同配置。|
|给定目标后能否自动提出并解答字段充分性问题|[Discover](lean/Discover.lean)、[Replay](lean/Replay.lean)、[生成与反证](checks/discover.py)|四种编码共 72 个字段子集，66 个有同键异答，6 个域内充分。另查 12 个接口，5 个有冲突。工伤对照中，原时钟 2881 分钟相同，初诊差取 0 和 1，折算后分处 2880 分钟边界两侧。|
|可否少比较一些行对|[Cut](lean/Cut.lean)、[等代价连通检查](checks/edges.py)|对每个代价阈值保留可达关系。72 项中从 2,900 对降至 833 对，最小距离或无反例逐项相同。仅保连通性会把代价 1 错报成 2。未计建图耗时。|
|实现、命题与回归都同意时会不会共同出错|[Repair](lean/Repair.lean)、[隐藏变换](data/challenge.json)、[交叉核对](checks/compare.py)|五表共 265 行，每表 9 题。45 题逐题对账相符，其中 35 题观察不足，另有 5 题观察足够却有三方同错行。2,385 行次里 310 行三方同错，617 行三方未达一致。三方输出为构造对照。|

补查原始列须命中每一对同键异答行之间的差异列。按列数计价时，[检测器](checks/detector.py)列出所有最少方案。20 题有并列方案。另验 8,112 组小表扰动。输入格式检查能拒绝单边缺行，若输入和参照一起删掉同一行，内部结构仍可能自洽。必须回查独立覆盖依据。

## 二　目标本身也可能缺失

[Cover](lean/Cover.lean)讨论外部问题能否由已有判断确定。[Verdict](lean/Verdict.lean)、[Joint](lean/Joint.lean) 和 [Audit](lean/Audit.lean)分别处理缺证、联合见证与最少反证。对非空域且每行可独立补全的情形，同键组能否选出一致答案取决于所有行的候选集合有没有公共元素。若三行分别允许 {甲,乙}、{乙,丙}、{甲,丙}，任意两行都能取同答，却不能给三行统一作答。最小反证需要三行。

三行有 5 种键分组，每行在三种答案中任选子集。[穷举](checks/coverage.py)核对 2,560 张表、8,640 个完整赋值。845 张没有可行补全，426 张必然不足，880 张随补全而异，409 张在每个补全内均充分。426 张中有 6 张至少要三行反证。空域另验。逐补全充分仍可能随补全改变答案。若补全之间有关联，须另核[共同可行性](lean/External.lean)，不能把每列的可能值随意组合。

[动作与事件对照](checks/roles.py)借鉴[统一句法草稿固定版本第 37 条切片](https://github.com/lean-cn-law/lean-cn-law/blob/9ea7b9cd1c83182646ecb9a18f18d422ac0a144f/CnLaw/Semantics/Constitution/2-FundamentalRightsAndDuties/037-PersonalFreedom.lean#L151-L179)。按三个备选动作和一个执行位做三值补全。互换批准和决定位，81 组最终状态完全相同，54 组依据元组改变。完整二值事件按位误并，256 对里 14 对会拼出单个事件均不满足的条件。这是独立公式对照，未复现上游缺陷，不含整条宏或外部比较器的执行。

## 三　从请求文字到独立目标

在指定词典、许可分析树和作用符语义下，[Signed](lean/Signed.lean)按路径生成目标，[Envelopes](lean/Envelopes.lean)区分必有、可有可无、必无和未解析。[Boundary.exact_at](lean/Boundary.lean)要求单项答案在对侧各有同答见证。若要支持任意后续布尔判断，[Joint.sourceProfile](lean/Profile.lean)要求整行有共同见证。逐列各找一个见证会丢掉组合关系。以上证明没有为所有中文表达提供完整词典，也没有证明 Python 分词器在任意输入上等同于 Lean 语义。

[首批四则](data/early.tsv)筛查全为阳性，恒报有也会命中，不能证明特异性。揭示后另拟 12 句，旧筛器只答对 9 句。随后的[新输入](data/facts.json)由另一方独立选择并遮去答案，研究方固定[生成规则](checks/generate.py)后给出首次预测。[逐条来源与评分](data/cases.tsv)含 10 个公开页面上的 12 个请求片段，劳动争议、人格权和行政诉讼各有两正两负。这里的独立限于选样与预测的分工，不能证明预训练未见。公开后只作回归。

|问题|首答|具体局限|
|---|---|---|
|有无实体金钱请求|11/12，真阳 5、真阴 6、误报 0、漏报 1|漏掉[退费请求](https://www.court.gov.cn/zixun/xiangqing/125871.html)。忽略作用域也为 11/12。|
|请求给付还是确认免付等方向|11/12|忽略作用域为 10/12，差异仅来自一个免付请求。|
|用请求推测是否已有实体处理|9/11，真阳 3、真阴 6、误报 1、漏报 1|误把[程序处理](https://www.ddk.gov.cn/bm/qsfj/zwxx_55619/dt/202204/t20220401_10579398.html)计作实体处理。另一项[处理情况未明](https://www.court.gov.cn/zixun/xiangqing/401172.html)，程序报有，单列不纳入 11 条。|

[Reset](lean/Reset.lean)区分新请求与历史转述。删除“不请求支付工资，但请求支付违约金”中的逗号，旧程序会连第二项也否掉。[揭示后诊断](checks/diagnostic.py)在 108 个跨请求模板中将错误从 54 降至 0，却把 3 个历史转述对照从全对变成全错。未改原预测，也不把事后规则计入首答。实际接入须独立证明请求范围、方向、层次和实体处理。

## 四　判断变更后哪些证书仍可用

[Recheck.safe_iff 与 least_exact](lean/Recheck.lean)把每个可行的前后配对视作一行，以指定判断是否保持为目标。固定一种可用的额外读数，若它能区分同观察下所有异答对，恰需对有冲突的观察类补查，按集合包含关系最少。若连补查后也不可区分，就应保留未决。只要求不错误放行时，一律拒绝也能做到零查询，这与准确决定能否沿用的目标不同。

[行政与刑期输入](data/inputs.json)中，P1、P2 两审均见撤销动作，所撤销对象却不同。相同刑期上限也不能决定某个测试值是否落在区间内。C4 缺各罪数据，不从结果倒填输入。比较的是已声明的技术目标，未据此评价原裁判。

[Growth](lean/Growth.lean)与[删行再恢复](checks/growth.py)给出复用的另一条限制。2,385 次中，2,304 次保留所有原最少方案，17 次最少列数不变但部分方案失效，64 次最少列数增加。复核时需逐项核对适用域、对象、目标、版本、代价与具体方案。答案相同不能代替理由、来源、许可和签认分别核验。

## 复用与归档

上述观察复用、自动出题、跨模型补查、目标覆盖、否定作用域五批材料与共同见证补充共用一个入口。每个依赖只留一份，表上命题和模型切片按固定输入重建。原始工作日志、机器配置、独立留出及非公开材料不随包发布。详见[域约定](domains.md)、[计分表](data/score.json)和[源文件清单](SHA256SUMS)。
