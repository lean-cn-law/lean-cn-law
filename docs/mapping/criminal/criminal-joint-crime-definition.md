## 《刑法》第二十五条：共同犯罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二十五条：共同犯罪是指二人以上共同故意犯罪。二人以上共同过失犯罪，不以共同犯罪论处；应当负刑事责任的，按照他们所犯的罪分别处罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.JointCrimeDefinitionCrime` · 命名空间 `CnLaw.Semantics.CriminalJointCrimeDefinition`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第25条第一款（共同犯罪） | 二人以上 ∧ 共同故意犯罪 → 共同犯罪成立。 | `art25_joint_crime_iff`, `art25_joint_crime_negated_iff`, `art25_joint_crime_edges` |
| 第25条第二款（共同过失犯罪排除） | 二人以上 ∧ 共同过失犯罪 → 不以共同犯罪论处。 | `art25_joint_negligent_exclusion_iff`, `art25_joint_negligent_exclusion_negated_iff`, `art25_joint_negligent_exclusion_edges` |

**未纳入本模块。** “二人以上”“共同故意犯罪”“共同过失犯罪”“应当负刑事责任”的认定，共同犯罪人的分类（主犯、从犯、胁从犯、教唆犯）与第26条至第29条处罚原则，“按照他们所犯的罪分别处罚”的分别处罚裁量，均由外部规范或事实核定。

**适用说明。** 第25条第一款共同犯罪为“二人以上 ∧ 共同故意犯罪”；第二款“二人以上共同过失犯罪”不以共同犯罪论处。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.JointCrimeDefinitionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/JointCrimeDefinitionCrime.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第025条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-joint-crime-definition.json`](../../../data/semantic_coverage/criminal-joint-crime-definition.json)。
