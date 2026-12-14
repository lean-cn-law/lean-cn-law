# 共享证据对接规格与验收样例

[T02.1](https://github.com/lean-cn-law/lean-cn-law/issues/1966) 约定如何从证明或机器发现找到争点，以及如何从一句批注回到当时的依据。下文区分已有校验与拟议验收，自动导入与跨专题影响反查不在本规格的实现范围内。

## 一、共用证据与字段责任

共用证据是保留原材料并建立双向引用。证明成立、法源与模型对照、人工解释意见分别记录。同一审阅目标可对应多份证据；题号只定位题包，`ReviewVote` 汇总不能反推个人意见。

复用[审阅接口](../../CnLaw/Kernel/InterpretationReview.lean)、[适配器](../../CnLawNormVerify/Adapter.lean)与[T01校验器](../../scripts/review_points.py)，不另造 schema。

| 责任方 | 现有字段及责任 |
| --- | --- |
| 上游与审核侧 | `ReviewTarget.provision` 保留法源、版别、条款位置；`subject` 区分解释、候选及发现；`revision` 由审核侧核验提供，不能从声明名称推算 |
| 出题方、可信清单保管方 | `review-points/1` 的 `demo/id/key/edition/points`；争点为 `id/prompt/anchors`，选区为 `field/start/quote` |
| 记录准备者 | `review-point-record/1` 复制四项题包绑定，填写 `point_id/point_key`；后者是完整争点对象经 canonical 序列化后的 UTF-8 SHA-256 |
| 意见提供者、记录工具 | `actor/kind/round/revision` 保留身份类别及修订；`assessment` 取原题选项，`reason` 非空，空 `sources` 仅允许 `unknown` |
| 模型提供者 | 仅模型记录附带 `model/snapshot/prompt_version`，均为自报；这里的 `snapshot` 不是法源快照 |

T01 严格检查字段集合，不接受额外的审阅目标、证明或授权字段。`provision.edition`、语料 `edition`、模型与定理提交、审核 `revision`、`point_key`、意见修订号各自独立。

**拟议关系**包括原始证据出处、实际读法、证明前提与结论、诊断产物及运行范围。产物提供方举证，对接方核对版本组合及对应关系；这些不是 T01 已有字段，也不能仅靠修改旧键补成关联。

每次关联须能还原以下两端。上游端固定法源位置、审阅对象与审阅版本，另存读法、模型及定理的提交和声明位置、诊断输入与输出的出处。下游端固定可信题包的四项绑定、争点标识和摘要，再定位意见链与修订号。允许一份依据支持多个争点，逐条说明支持范围，不按相同引文自动关联。仅在逐项核对证据版本一致后，才可合并统计。缺失或冲突的版本不得当作相等。

## 二、双向追溯与缺失处理

正向从证明或诊断的固定版本出发，核对法源、审阅目标，再唯一匹配同版可信题包及争点。反向从原始批注和修订出发，返回题内选区、当时原文、读法、证明范围及支持和相反依据。

任何断点都须说明缺什么、停在哪里：

- 未匹配或匹配有歧义：保留原发现，明确未关联，不假定已有队列，不绕过 T01。
- 缺原文、真实读法、证明或诊断产物：分别列缺；不能用题面摘要冒充官方原文。
- 无关联 Reading 的发现：保留原类型，不补造读法；未知诊断继续待核。
- 版本组合变化：旧意见可回放，新版不继承已审；仅模型前提改变也适用。

上述是验收报告用语，不是新增存储字段。第 97 条夹具尚未提供两个争点到真实定理、ReviewTarget 和当次诊断的逐项绑定，不能声称全链路已通。

## 三、劳动合同法第 97 条：已有精确样例

**追溯练习。** 从 [按月边界定理](../../CnLaw/Findings/NationalAudit/Social.lean#L253-L258) 出发，输入为起始月 `hireMonth : Nat`。定理分别刻画二倍工资窗口和满一年节点相对施行月的边界。对照 [原题依赖说明](README.md) 可定位下列题包。下面的两个争点分别询问能否推到具体日期，不能从月份直接补出日。

反向从 `reviewer-a` 对 `one-year` 的第 2 次修订出发，按同轮记录的题包绑定和争点摘要查清单，核对 `summary@83`，再检查定理第三个等价式中的月份相等条件。题内摘要不是官方条文。此处是人工核对路径，不能由同题关系推定两个争点都已绑定定理。

完整输入沿用[争点清单](../../scripts/tests/fixtures/review_points/points.json)和[模拟记录](../../scripts/tests/fixtures/review_points/records.jsonl)，不改夹具。

    id = 896a74238945
    key = 0d1f30d6d0e6b1dbf5e8057a
    edition = 8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f
    demo = true

| 争点 | 原题待核命题及精确选区 |
| --- | --- |
| `one-year` | 按月模型是否足以确定满一年节点的具体日期；`headline@19`：“第14条满一年节点”；`summary@83`：“恰在2008年1月” |
| `double-wage` | 仅凭补签期限能否确定二倍工资起算日；`quote@27`：“自本法施行之日起一个月内”；`headline@12`：“第82条窗口” |

偏移从零起按 Unicode 码点计算。选区匹配只证明题内定位正确。

在原题仍能唯一定位且题包同版的前提下，运行：

    python scripts/review_points.py scripts/tests/fixtures/review_points/points.json scripts/tests/fixtures/review_points/records.jsonl --allow-demo

预期输出如下。

    Validated 896a74238945 (demo) | 2/2 points with records | 3 model and 2 human revisions | 4 chains

| 输入或操作 | 预期结果 |
| --- | --- |
| 读取 `one-year` 的两次人工修订 | `reviewer-a` 同一轮保留第1版 `unknown`、第2版 `no`，不是两名审阅者 |
| 转到 `double-wage` | 只有模型记录，不沿用第一争点的人工判断 |
| 只改记录的 `point_id` 为另一争点，保留旧 `point_key` | T01 拒绝争点与摘要不匹配 |
| 把第二条人工修订的 `revision` 从2改为3 | T01 拒绝修订断号 |
| 保持题号、题键、语料版和争点内容不变，只改变定理依赖的模型前提 | 原记录仍可按原证据回放；不得计入新证据版本的已审统计 |

最后一行是对接层预期，T01 不读取模型前提，不能独立保证。修订链按 `(point_id,kind,actor,round)` 区分；覆盖两争点不等于两争点均经人工复核。将两条人工修订的标识与摘要一起换成第二争点的合法值，保持原话不动，T01 仍可通过。对接时必须返回原始批注核对归属，不能把格式校验当作内容确认。

## 四、宪法第 111 条：构造场景与真实诊断分开

“遗漏‘等’”与“职责归属”是两个待核问题。本例未绑定真实快照、抽取记录和诊断产物，也未匹配可信题包。

下表仅构造接口输入。设测试者提供合成快照 `S`、条号 `a`、路径 `p`，审核版本 `r` 非空；合成法源位置 `P = ⟨.registered S.law, S.edition, a, p⟩`，审核版本另传。它们不冒充第 111 条真实材料。

| 构造输入 | 按代码预期 |
| --- | --- |
| 覆盖缺口示例：行的 `path=p`、`quote="synthetic"`、`coverage=.quotationOnly`；调用 `RecordCoverageRow.reviewTarget?`，传入 `S,a,r` | 返回 `some`；发现标识为 `norm-coverage:quotation-only:synthetic`，无关联 Reading |
| 调用 `ProjectionDiagnosis.reviewTarget?`：`.structuredDivergence`、`P`、`readingId="fixture-reading"`、`projectionId="fixture-duties"`、`r` | 返回 `some`；发现标识为 `"norm-projection:fixture-duties:" ++ reprStr diagnosis`，关联所传 readingId |
| 投影改为 `.agrees`；覆盖改为 `.enumerationProjection`；或任一审核版本为空 | 分别返回 `none`，须区分“本接口不产发现”和“缺审核版本” |

只有引句不等于已检出漏字，投影分歧也不能直接定性为职责误归。发现标识可能重复，例如同一路径存在两条相同引句，须保留原始行定位，不能单独用标识去重。覆盖构造器没有调用 `structuredEvidence?` 核实行的来源；后者也仅在同条、同路径、已读且引句唯一时返回 Norm。`some` 不保证标识或来源有效，`none` 不代表原文完整覆盖。

真实样例须另交同版原文、原始结构化记录及诊断生成依据。两问题分别保留；未取得可信题包前明确阻断 T01 收录，不造题号或借用第 97 条引文。

## 五、后续实现与实测边界

T02.2 再实现导入、去重、拆分合并及第 194 条自动生成验收；T04—T06 自动接入新证据依赖该实现。T03 可用固定第 97 条材料并行试用。

律师可仅批注或保留意见。保留意见不得自动改写为 `unknown`。若原题无法表达该意见，先保留原话待确认，但不能把沉默、占位、跳过补成人工记录。网页与文本卡保留“先暂存后看 AI”作为可测试假设，由试用方记录查看顺序、占位和丢稿，不增加律师必填项。同题重复阅读的提速不归因于界面。

草稿恢复须保留原争点、原版；恢复失败须明示。人工原话与 AI 整理内容分别留存，AI 输出不能成为署名意见。暂存不授权公开；原话、整理内容或关联变化后，重新预览并确认实际发布包。

宪法第 80、89 条仅用于 [#2147](https://github.com/lean-cn-law/lean-cn-law/issues/2147) 边界讨论。沿已知依赖得到的 `affected` 不是影响全集；`unlinked`、`unresolved` 及编译比较状态须保留。零命中但覆盖不明仍属未知，不能据此免复核。指纹扰动不能替代真实改版验收，本页不计算召回率或认定法律漏审。
