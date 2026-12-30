## 《刑法》第七十七条：缓刑撤销

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十七条：第一款，被宣告缓刑的犯罪分子，在缓刑考验期限内犯新罪或者发现判决宣告以前还有其他罪没有判决的，应当撤销缓刑，对新犯的罪或者新发现的罪作出判决，把前罪和后罪所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。第二款，被宣告缓刑的犯罪分子，在缓刑考验期限内，违反法律、行政法规或者国务院有关部门关于缓刑的监督管理规定，或者违反人民法院判决中的禁止令，情节严重的，应当撤销缓刑，执行原判刑罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ProbationRevocationCrime` · 命名空间 `CnLaw.Semantics.CriminalProbationRevocation`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第77条第一款（撤销事由） | 缓刑考验期限内犯新罪 ∨ 发现判决宣告以前还有其他罪没有判决 → 应当撤销缓刑的事由成立。 | `art77_new_crime_grounds_iff`, `art77_new_crime_grounds_negated_iff`, `art77_new_crime_grounds_edges` |
| 第77条第二款（撤销事由） | （违反缓刑监督管理规定 ∨ 违反禁止令） ∧ 情节严重 → 应当撤销缓刑的事由成立。 | `art77_violation_grounds_iff`, `art77_violation_grounds_negated_iff`, `art77_violation_grounds_edges` |
| 第77条撤销后处理档次 | 撤销事由成立 ∧ 因新罪或漏罪撤销 → 对新罪或新发现的罪作出判决，依照第69条决定执行的刑罚；撤销事由成立 ∧ 非因新罪或漏罪撤销 → 执行原判刑罚；两档互斥。 | `art77_consequence_tiers_iff`, `art77_consequence_tiers_negated_iff`, `art77_consequence_tiers_exclusive`, `art77_consequence_tiers_edges` |

**未纳入本模块。** “缓刑考验期限内”“犯新罪”“发现判决宣告以前还有其他罪没有判决”“情节严重”的认定，第69条数罪并罚的具体规则、第76条考验期满的处理、宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第77条第一款事由为“犯新罪 ∨ 发现漏罪”；第二款事由为“（违反监督管理规定 ∨ 违反禁止令） ∧ 情节严重”；撤销后处理分两档（数罪并罚档与执行原判刑罚档，两档互斥）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationRevocationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationRevocationCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第077条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-probation-revocation.json`](../../../data/semantic_coverage/criminal-probation-revocation.json)。
