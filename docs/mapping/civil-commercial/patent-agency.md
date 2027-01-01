## 《专利法》第十八条：专利代理机构委托与保密义务

《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）第十八条分三款规定：无经常居所或营业所的外国主体在华办理专利事务应委托依法设立的专利代理机构；中国单位或个人在国内可以委托专利代理机构；专利代理机构应遵守法律法规、按委托办理事务并负保密责任，具体管理办法由国务院规定。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAgency`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAgency`。与既有 `Patent*` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第18条第1款 | 无住所外国主体在华申请或办理其他专利事务时，须委托依法设立的专利代理机构；未办理视为未触发。 | `art18_paragraph1_iff`, `art18_paragraph1_negated_iff`, `art18_paragraph1_edges` |
| 第18条第2款 | 中国单位或个人在国内申请或办理其他专利事务时，可以委托依法设立的专利代理机构；未办理视为未触发。 | `art18_paragraph2_iff`, `art18_paragraph2_negated_iff`, `art18_paragraph2_edges` |
| 第18条第3款 | 遵守法律法规 ∧ 按委托办理事务 ∧ 公布公告前对发明创造内容保密 ∧ 具体管理办法由国务院规定 → 第3款要求成立。 | `art18_paragraph3_iff`, `art18_paragraph3_negated_iff`, `art18_paragraph3_edges` |

**未纳入本模块。** 主体资格、依法设立、委托办理、保密责任及管理办法的具体认定，由外部事实或有权解释核定；第2款“可以”为授权性规范而非强制委托。

**适用说明。** 第1、2款为条件规范 `condition.not.or consequence`，第3款为强克莱尼合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAgency`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAgency.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_03_003/articles/第018条.md`；全国覆盖登记见 [`data/semantic_coverage/patent-agency.json`](../../../data/semantic_coverage/patent-agency.json)。
