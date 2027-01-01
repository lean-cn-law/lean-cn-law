## 《黑土地保护法》第七条：宣传教育与表彰奖励

《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）第七条分两款规定各级人民政府加强宣传教育、提高全社会保护意识，以及对做出突出贡献的单位和个人按国家规定给予表彰和奖励。

模块 `CnLaw.Semantics.Ecology.BlackSoil.EducationAndCommendation`，命名空间 `CnLaw.Semantics.BlackSoil.EducationAndCommendation`。与既有 `BlackSoil` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第7条第1款 | 加强宣传教育 ∧ 提高全社会黑土地保护意识 → 第1款要求成立。 | `art7_paragraph1_iff`, `art7_paragraph1_negated_iff`, `art7_paragraph1_edges` |
| 第7条第2款 | 做出突出贡献时，须依国家有关规定给予表彰 ∧ 奖励；无突出贡献视为未触发。 | `art7_paragraph2_iff`, `art7_paragraph2_negated_iff`, `art7_paragraph2_edges` |

**未纳入本模块。** 宣传教育、意识提高、突出贡献及表彰奖励的具体认定，由外部事实或有权解释核定。

**适用说明。** 第1款为强克莱尼合取，第2款为条件规范 `condition.not.or consequence`。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Ecology.BlackSoil.EducationAndCommendation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/EducationAndCommendation.lean --check-downstream`（生成 16 个候选：16 有效、0 无效；拦截 16/16，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_07_021/articles/第007条.md`；全国覆盖登记见 [`data/semantic_coverage/black-soil-education-commendation.json`](../../../data/semantic_coverage/black-soil-education-commendation.json)。
