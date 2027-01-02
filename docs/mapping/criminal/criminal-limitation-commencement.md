## 《刑法》第八十九条：追诉期限的起算与中断

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十九条：追诉期限从犯罪之日起计算；犯罪行为有连续或者继续状态的，从犯罪行为终了之日起计算。在追诉期限以内又犯罪的，前罪追诉的期限从犯后罪之日起计算。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.LimitationCommencementCrime` · 命名空间 `CnLaw.Semantics.CriminalLimitationCommencement`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第89条第一款（起算规则） | 犯罪行为有连续或者继续状态 → 从犯罪行为终了之日起计算；无连续或者继续状态 → 从犯罪之日起计算；两规则互斥。 | `art89_commencement_tiers_iff`, `art89_commencement_tiers_negated_iff`, `art89_commencement_tiers_exclusive`, `art89_commencement_tiers_edges` |
| 第89条第二款（重新起算） | 在追诉期限以内又犯罪 → 前罪追诉的期限从犯后罪之日起计算；否则不从犯后罪之日起重新起算；两情形互斥。 | `art89_restart_tiers_iff`, `art89_restart_tiers_negated_iff`, `art89_restart_tiers_exclusive`, `art89_restart_tiers_edges` |

**未纳入本模块。** “连续或者继续状态”“犯罪行为终了之日”“追诉期限以内又犯罪”的认定，第87条追诉期限本身、第88条不受追诉期限限制的情形，均由外部规范或事实核定。

**适用说明。** 第89条第一款以“犯罪行为有连续或者继续状态”划分“从犯罪行为终了之日起计算”与“从犯罪之日起计算”两种互斥起算规则；第二款以“在追诉期限以内又犯罪”划分“从犯后罪之日起计算”与“不从犯后罪之日起重新起算”两种互斥情形。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationCommencementCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationCommencementCrime.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第089条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-limitation-commencement.json`](../../../data/semantic_coverage/criminal-limitation-commencement.json)。
