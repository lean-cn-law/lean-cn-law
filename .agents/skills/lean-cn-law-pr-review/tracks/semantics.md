# Track S — 法律语义与解释专项清单

> **仅当 PR 涉及法律条文理解、语义建模、漏洞/反例定性、法学复核或专题登记时读取本文件。**

## 一、法学维护者专属：Lean 差异转译表（改动 Lean 法律语义时必填）

在评审正文中先给出以下平实中文对照表，让法学背景维护者无需读 Lean 语法即可 2 分钟核验法理前提：

```markdown
| 目标法条与施行版本 | Lean 模型纳入的显性前提 | 留作外部输入/裁量的事实 | 定理证成的核心结论或反例 | 是否存在隐藏冲突或术语混淆风险 |
|---|---|---|---|---|
| 《XX法》第 X 条第 Y 款（YYYY 版） | … | … | … | 无 / 需关注：[具体说明] |
```

> 对每条反例或结论逐项标明：**哪一个前提直接来自法条原文，哪一个是建模者额外补入或省略的条件**。

## 二、逐项核查

1. **原文逐字与施行版本**：引文、条/款/项定位、生效/废止日及 `Status.repealed` 与 `corpus/` 及官方来源逐字一致；司法解释引用主法条号疑有错位时，核对 [`reports/edition_links.md`](../../../../reports/edition_links.md) 排除旧版重编误报。
2. **反隐藏冲突铁律（No-Hiding Rule）**：核查是否为了凑“正面通过定理”擅自添加原文不存在的前置假设、收窄输入域或裁剪边界，从而隐藏边界真空、算术/罚则倒挂或跨法冲突；是否存在 `True`、`1 = 1` 或循环预设矛盾的假定理。
3. **法律术语相对性（Legal Term Relativity）**：同名异义中文法律术语（如善意、占有、亲属、重大损失、经营者等）须按具体法律与条款限定作用域，除非制定法明文转致，禁止强行合并为单一全局类型。
4. **配套规范联核与三类诚实定性**：新增缺陷/反例须核查生效司法解释、行政法规、部门规章及登记提交材料规范；多重合法解释须通过 [`CnLaw/Kernel/Interpretation.lean`](../../../../CnLaw/Kernel/Interpretation.lean) 并列建模；严格区分 `legislativeDefect` / `interpretiveGap` / `constructiveLeave`，不将有意留白夸大为漏洞。
5. **独立边界反例与 Option A 实质门槛**：对 `data/semantic_coverage/` 增量，运行 `python scripts/semantic_batch.py --base "<base>"` 核对法条、版本与定理结论；按 [`docs/decisions.md`](../../../../docs/decisions.md) Option A 拒绝单句定额罚款等浅层存根，用原文独立推导一个会改变结果的边界或例外，区分首次新建、补录旧成果与既有修正。
6. **法学复核记录与专题笔记**：涉及 `docs/topics/` 或 `docs/review/` 时，核验争点定位、原帖出处、修改模型后是否重跑原反例及本应适用的正面场景；已公开缺陷定性变更须交由具备法学背景的维护者与领域负责人共识拍板并写入 [`docs/decisions.md`](../../../../docs/decisions.md)。
7. **法学检索 MCP 陷阱与版权红线**：若使用了法学检索 MCP，按 [`legal-mcp-probe.md`](../../lean-cn-law-legal-review/legal-mcp-probe.md) 核查——严禁据 `recognize_case_numbers` 认定案号真实性、严禁聚法失信个人数据或威科先行未脱敏当事人信息入库、`judgmentDate` 非裁判日；绝对不含受版权保护的商业专著（如《理解与适用》出版文字）或商业库抓取片段。
