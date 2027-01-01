## 《专利法》第二十一条：专利行政部门服务标准与保密责任

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第二十一条分三款规定国务院专利行政部门依法处理专利申请和请求的客观、公正、准确、及时要求；加强专利信息公共服务；以及申请公布或公告前的保密责任。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministrationStandards`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministrationStandards`。与既有 `Patent*` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第21条第1款 | 客观 ∧ 公正 ∧ 准确 ∧ 及时 ∧ 依法处理申请和请求 五项全部成立 → 第1款要求成立。 | `art21_paragraph1_iff`, `art21_paragraph1_negated_iff`, `art21_paragraph1_edges` |
| 第21条第2款 | 建设公共服务体系 ∧ 完整准确及时发布信息 ∧ 提供基础数据 ∧ 定期出版公报 ∧ 促进传播利用 五项全部成立 → 第2款要求成立。 | `art21_paragraph2_iff`, `art21_paragraph2_negated_iff`, `art21_paragraph2_edges` |
| 第21条第3款 | 在申请公布或者公告前成立时，工作人员及有关人员对内容负保密责任；公布或公告后视为未触发。 | `art21_paragraph3_iff`, `art21_paragraph3_negated_iff`, `art21_paragraph3_edges` |

**未纳入本模块。** 各项要求履行、公布公告、工作人员及有关人员范围和保密内容认定，由外部事实或有权解释核定。

**适用说明。** 第1、2款为强克莱尼合取；第3款为条件规范 `condition.not.or consequence`。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAdministrationStandards`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAdministrationStandards.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第021条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-administration-standards.json`](../../../data/semantic_coverage/patent-administration-standards.json)。
