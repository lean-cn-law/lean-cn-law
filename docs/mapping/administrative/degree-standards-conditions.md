## 《学位法》第十一条、第十七条、第十八条、第二十二条：学位授予标准、条件与评价（专题批次）

《中华人民共和国学位法》（cn_04_079，2024-04-26 通过，2025-01-01 施行）本批按标准与条件专题覆盖第 11 条学位评定委员会及分委员会事项确定公布、第 17 条学科与学位授予点布局及特别规定权（两款）、第 18 条学位申请人基本要求及授予条件（两款）、第 22 条学位授予具体标准制定公布。

模块 `CnLaw.Semantics.Administrative.Degree.StandardsAndConditions`，命名空间 `CnLaw.Semantics.Administrative.Degree.StandardsAndConditions`。与既有 `Degree.*` 模块及第一章批次不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第11条 | 组成人员、任期、职责分工、工作程序均由学位授予单位确定并公布 四项全部成立 → 第11条要求成立。 | `art11_iff`, `art11_negated_iff`, `art11_edges` |
| 第17条第1款 | 优化布局 ∧ 加强基础/新兴/交叉学科建设 → 第1款要求成立。 | `art17_paragraph1_iff`, `art17_paragraph1_negated_iff`, `art17_paragraph1_edges` |
| 第17条第2款 | 基于国家重大等需要 ∧ 可另行规定设置布局授予条件程序 → 第2款要求成立（授权规范）。 | `art17_paragraph2_iff`, `art17_paragraph2_negated_iff`, `art17_paragraph2_edges` |
| 第18条第1款 | 拥护党的领导 ∧ 拥护社会主义制度 ∧ 遵守宪法法律学术道德规范 → 第1款要求成立。 | `art18_paragraph1_iff`, `art18_paragraph1_negated_iff`, `art18_paragraph1_edges` |
| 第18条第2款 | 高校科研机构学习或国家规定方式教育 ∧ 达到学业学术专业水平时，单位须依第19–21条条件授予学位；条件不成立视为未触发。 | `art18_paragraph2_iff`, `art18_paragraph2_negated_iff`, `art18_paragraph2_edges` |
| 第22条 | 制定各学科专业具体标准 ∧ 依第18–21条结合本单位标准 ∧ 科学导向听取意见 ∧ 公布 四项全部成立 → 第22条要求成立。 | `art22_iff`, `art22_negated_iff`, `art22_edges` |

**未纳入本批。** 第 17 条第 2 款“国家重大需求和经济发展、科技创新、文化传承、维护人民群众生命健康需要”、第 18 条第 2 款第 19–21 条具体条件及第 22 条学术评价标准由外部事实/有权解释与对应模块另行核验；第 12–16、19–21 条主干已有覆盖不重复。

**适用说明。** 本批 6 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；第 18 条第 2 款采用条件规范 `condition.not.or consequence`。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Degree.StandardsAndConditions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/Degree/StandardsAndConditions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_079/articles/第011、017、018、022条.md`；全国覆盖登记见 [`data/semantic_coverage/degree-standards-conditions.json`](../../../data/semantic_coverage/degree-standards-conditions.json)。
