## 《刑法》第八十六条：假释撤销

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十六条：第一款，被假释的犯罪分子，在假释考验期限内犯新罪，应当撤销假释，依照本法第七十一条的规定实行数罪并罚。第二款，在假释考验期限内，发现被假释的犯罪分子在判决宣告以前还有其他罪没有判决的，应当撤销假释，依照本法第七十条的规定实行数罪并罚。第三款，被假释的犯罪分子，在假释考验期限内，有违反法律、行政法规或者国务院有关部门关于假释的监督管理规定的行为，尚未构成新的犯罪的，应当依照法定程序撤销假释，收监执行未执行完毕的刑罚。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ParoleRevocationCrime` · 命名空间 `CnLaw.Semantics.CriminalParoleRevocation`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第86条第一、二款（撤销事由） | 假释考验期限内犯新罪 ∨ 发现判决宣告以前还有其他罪没有判决 → 应当撤销假释的事由成立。 | `art86_new_crime_grounds_iff`, `art86_new_crime_grounds_negated_iff`, `art86_new_crime_grounds_edges` |
| 第86条第三款（撤销事由） | 有违反假释监督管理规定的行为 ∧ 尚未构成新的犯罪 → 应当依照法定程序撤销假释的事由成立。 | `art86_violation_grounds_iff`, `art86_violation_grounds_negated_iff`, `art86_violation_grounds_edges` |
| 第86条撤销后处理档次 | 事由成立 ∧ 因新罪或漏罪撤销 → 依照第71条或第70条实行数罪并罚；事由成立 ∧ 非因新罪或漏罪撤销 → 收监执行未执行完毕的刑罚；两档互斥。 | `art86_consequence_tiers_iff`, `art86_consequence_tiers_negated_iff`, `art86_consequence_tiers_exclusive`, `art86_consequence_tiers_edges` |

**未纳入本模块。** “假释考验期限内”“犯新罪”“发现判决宣告以前还有其他罪没有判决”“违反假释监督管理规定”“尚未构成新的犯罪”的认定，第70条、第71条数罪并罚的具体规则、第85条考验期满的处理、刑期计算，均由外部规范或事实核定。

**适用说明。** 第86条第一、二款事由为“犯新罪 ∨ 发现漏罪”（分别依第71条、第70条数罪并罚）；第三款事由为“违反假释监督管理规定的行为 ∧ 尚未构成新的犯罪”；撤销后处理分两档（数罪并罚档与收监执行剩余刑期档，两档互斥）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ParoleRevocationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ParoleRevocationCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第086条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-parole-revocation.json`](../../../data/semantic_coverage/criminal-parole-revocation.json)。
