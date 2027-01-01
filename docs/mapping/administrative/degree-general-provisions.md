## 《学位法》第一条至第九条：总则与学位工作体制（第一章批次）

《中华人民共和国学位法》（cn_04_079，2024-04-26 通过，2025-01-01 施行）第一章第 1–9 条：立法目的与依据、学位制度与类型、指导思想、申请资格、学位授予单位与授予点、国务院学位委员会及专家组、国务院教育行政部门、省级学位委员会与省级教育行政部门、学位评定委员会职责与分委员会授权。

模块 `CnLaw.Semantics.Administrative.Degree.GeneralProvisions`，命名空间 `CnLaw.Semantics.Administrative.Degree.GeneralProvisions`。与既有 `Degree.Authorization`、`GrantingProcedure` 等模块不重复；本 PR 按第一章合批覆盖第 1–9 条共 14 个模型。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第1条 | 七项立法目的与根据宪法全部成立 → 第1条要求成立。 | `art1_iff`, `art1_negated_iff`, `art1_edges` |
| 第2条 | 学位制度 ∧ 学士硕士博士 ∧ 学术/专业类型等 ∧ 按学科门类专业类别授予 → 第2条要求成立。 | `art2_iff`, `art2_negated_iff`, `art2_edges` |
| 第3条 | 六项指导思想要求全部成立 → 第3条要求成立。 | `art3_iff`, `art3_negated_iff`, `art3_edges` |
| 第4条 | 拥护党的领导与社会主义制度、中国公民、学习或国家规定方式教育、达到学业/学术/专业水平时，可依法申请学位（条件规范）；任一前提不成立视为未触发。 | `art4_iff`, `art4_negated_iff`, `art4_edges` |
| 第5条 | 经审批取得资格的高校科研机构为授予单位 ∧ 学科专业为授予点 ∧ 可依法授予学位 → 第5条要求成立。 | `art5_iff`, `art5_negated_iff`, `art5_edges` |
| 第6条（三款） | 国务院设学位委员会并领导全国学位工作；组成与任免及每届任期 5 年（精确 Nat）；设专家组负责评审评估/监督/咨询 → 各款要求成立。 | `art6_paragraph1_iff`, `art6_paragraph2_iff`, `art6_paragraph3_iff` |
| 第7条（两款） | 国务院学位委员会在国务院教育行政部门设办事机构并承担日常工作；国务院教育行政部门负责全国学位管理 → 各款要求成立。 | `art7_paragraph1_iff`, `art7_paragraph2_iff` |
| 第8条（两款） | 省级政府设省级学位委员会并受国务院学位委员会指导领导本区域工作；省级教育行政部门负责本区域管理 → 各款要求成立。 | `art8_paragraph1_iff`, `art8_paragraph2_iff` |
| 第9条（两款） | 学位授予单位设学位评定委员会并履行六项职责（七项合取）；可设分委员会及委托职责（授权） → 各款要求成立。 | `art9_paragraph1_iff`, `art9_paragraph2_iff` |

**未纳入本批。** 第 10 条及以后条文留待后续章/专题批次；申请资格、授予资格、委员会职责及审批等具体认定，由外部事实或有权解释核定；第 6 条第 2 款“每届任期五年”采用精确 Nat 临界值 5（4/5/6 边界验证）。

**适用说明。** 本批 14 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；第 4 条采用条件规范 `condition.not.or consequence`。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Degree.GeneralProvisions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/Degree/GeneralProvisions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_079/articles/第001条.md` 至 `第009条.md`；全国覆盖登记见 [`data/semantic_coverage/degree-general-provisions.json`](../../../data/semantic_coverage/degree-general-provisions.json)。
