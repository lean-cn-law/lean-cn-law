---
name: lean-cn-law-formalize
description: "按法源与句法树形式化法律、迁移旧模型、衔接既有应用，并验证模型和证明。Use when implementing or migrating Lean legal models, competitive readings, case replay, semantic audits, scripts, CI or regression tests in lean-cn-law."
---

# 法律形式化：从法源到可核验的判断

先遵守 [AGENTS.md](../../../AGENTS.md)、[目录契约](../../../ARCHITECTURE.md) 和 [选题查重](../lean-cn-law-start/SKILL.md)。用户给定目标就执行；未给定时比较可交付的增量，按章或制度专题合批，复用权威目录。不凭当前 PR 或样例扩大授权范围。

## 1. 先确定架构与任务边界

| 当前任务 | 权威入口及写法 |
|---|---|
| 新建正式条文、迁移旧条文 | [新架构及应用衔接](architecture-and-interop.md)：从 `formalized_article` 的实际节点开始，作者只写树与必要语义证据。 |
| 维护未迁移的旧模型或调用方 | [旧架构关联细则](semantics-architecture-ref.md)：保留现有约定、来源和证明；未授权不改其他法律。 |
| 已有模型迁移 | [迁移步骤](syntax-migration-ref.md)：先冻结真实输出与调用，再迁实际语义；旧入口仅在仍有调用时以弃用薄投影保留。 |
| 竞争解释、Case、独立规范核验 | [新旧衔接参考](architecture-and-interop.md#应用衔接竞争解释和-case)、[规范关系](normative-relations.md)：同一选中来源、事实与时点，独立审阅，不伪造个案。 |
| 证明、工程、投稿及复核 | [贡献与验收参考](contribution-and-validation.md)、[证明自查](proof-and-modeling-checklist.md)、[法学复核](../lean-cn-law-legal-review/SKILL.md)。 |

不要因旧目录中有同名模型就把它当新树输入。内核不依赖具体法律；正式新树不直接或传递依赖旧模型、生成核验、案例或测试模块。旧代码可调用新树；反向导入禁止。

## 2. 新架构作者流程

1. **核实法源。** 固定官方版次、独立语料、条款项句地址、原文及标点；版次、公布与生效期间、事实时点和解释效力分别核实；同日不同事实时刻不可合并。无独立来源保持未决，不套用现行版。宪法历史先看 `corpus/constitution-history/reconstruct.py`，按实际修正范围而非同号猜沿革。
2. **逐句分析。** 一个原句一棵整树；按实际 POS、依存、主从句、修饰、条件、否定、例外、量化及并列层级定位。列有依据的结构候选并比较理由；词法可能改变句法，回查后再定稿。相邻、顿号或同词性不自动证明共享范围。参照 [逐条复核](article-audit.md)；拿不准查 [汉语树库指南](https://www.cs.brandeis.edu/~clp/ctb/parseguide.3rd.ch.pdf) 与 [UD 共享依存](https://universaldependencies.org/u/overview/enhanced-syntax.html#conjoined-verbs-and-verb-phrases)，指南不决定法律解释。
3. **先查术语，必要时拆分。** 同义且作用域一致才复用；新增意义留实际节点，详见下节。整词及中心语保留独立概念；能改变法律判断的内部修饰、类别及角色不能吞成一字串。无独立意义的虚词和标点只表示真实结构。
4. **最少必要的作者数据。** 用当前原生树语法、`model`、`condition`、`as`、`use_term`、版次/作用域标记表达所需语义，不照抄旧函数。节点身份、类型、条件、关系、解释与来源分别在真正归属处声明；从这些数据唯一可推出的模型、枚举、查询、组合条件、证据核验、证明及审阅投影交内核。禁止为本条另写元组模型、列表、重复回调、历史模型别名或手工属性登记。无法由句法唯一确定的独立语义必须明确登记，不能令内核猜。
5. **真实多义表达。** 句法挂接候选与法律解释竞争各循原有接口。只在最小分歧节点登记有法源支持的候选、理由、适用范围和能区分的事实；证据不足不强行默认。条件派生及同版验证交通用查询，不把候选误成同一并列组。
6. **历史只写改动。** 复用统一版次登记，在受影响的实际最小节点使用 `retained_from` / `through`；原句或编号位置变更由已有 `source` 机制表达。不要逐版复制完整树、别名或模型。选择时严格区分实际缺席、缺证、冲突和已否。
7. **写后核验。** 同级竖线对齐，子层两格缩进，节点注记紧跟该节点；句子及短语的层级原文由 `python scripts/verification/article_layer_advisory.py --preview-labels <路径>` 从树只读生成供审阅，新作者不写或补写结构注释；仅在有意维护旧有生成注释时使用 `--fix`，随后无参数复验。原文重拼通过不证明关系和模型正确。审阅展示从真实结构和语义导出，语言由审阅客户端选择；仅有独立解释证据时才写必要审阅说明，不维护第二套语义文本。

最小人工夹具见 [作者示例](syntax-worked-examples.md)；实际简单条文看 [宪法第三十五条](../../../CnLaw/Semantics/Constitution/2-FundamentalRightsAndDuties/035-PoliticalFreedoms.lean)，竞争解释及修法看 [第一条](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/001-StateNature.lean)。先读当前声明和测试，不复制历史 API 片段。

## 术语：先查，再复用或导出

- 冷工作区先查 `python scripts/query_terminology.py --source-search '术语'`，再查同法同版前文。索引不完整、过期、未命中均非新增依据。
- 核实定义的真实归属和作用域。同一含义引用 `use_term`，只在确有独立复用价值的归属节点 `export_term`；已有稳定编号不得因移位或改名重建。首次同字未必是首次同义。
- 新导出、改名、竞争解释和跨模块引用需对照可信同提交全量索引及实际 Lean 导入关系，区分法源引证与实现依赖。见[详细术语查询与准入](terminology-ref.md)。

## 3. 验收与交付

- 同一真实来源、版次、解释与事实下核独立预期：主体、角色、条件、例外、极性、数量精确值、结果与缺证状态。时变关系使用统一时效/来源/证据模型；常量是特例，不另造关系引擎。依法适用、履行与责任不得混同。
- 发现矛盾、边界空白、竞争解释必须显性建模及证明，不补设原文外前提，不收窄输入，不弱化结论。反例按既有发现分片与[法学复核](../lean-cn-law-legal-review/SKILL.md)交接。
- 禁止 `sorry`、`admit`、`native_decide`、自定义公理和提高资源限制掩盖错误；所有公开定理遵守标准公理审计。金额、比例、期限用精确整数/有理数和真实日历。
- 单条边界回归放原文件 `CNLAW-EMBEDDED-TESTS`，跨条真实来源测试放本法律 `Tests/`，通用合成夹具放 `tests/fixtures/authoring/`；独立正反例和来源必须保留，已有任意事实定理覆盖的机械重复才可删除。不可凭测试行数或卡片数量判断完备。
- 开发定向用 `python scripts/author_preflight.py <路径>`；按 [预检参数和迁移验收](semantics-architecture-ref.md#作者预检参数) 运行术语/导入/原文、实际 Lean 测试、NormVerify、生成一致性及公理检查。只读检查与生成分开；不能手改全局自动产物。完整流程见[提交参考](contribution-and-validation.md)。
- 分别报告语料/树一致、语义/证明、旧新应用对照、法学复核、作者风格、生产编译/审阅/CI。实际记录提交、测试路径和结果，性能同机同缓存同任务对照；未运行或仅静态分析明确标注。既有适用门禁不因迁移而放宽。
- 提交、授权送审、草稿与维护者协作仍遵循仓库治理，[提交前复审](../../../docs/review/pre-submit-review.md) 与 [送审检查](../lean-cn-law-pr-repair/ready.md)；人类说明写清法条、独立意义、验证、缺口，不把机械清单当正文。
