## 《刑法》第四条：适用法律一律平等

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四条：对任何人犯罪，在适用法律上一律平等。不允许任何人有超越法律的特权。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.EqualityBeforeLawCrime` · 命名空间 `CnLaw.Semantics.CriminalEqualityBeforeLaw`。与既有模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第4条第一款（适用法律一律平等） | 对任何人犯罪 → 第4条第一款在适用法律上一律平等的适用对象成立（不因身份而差别适用）。 | `art4_equal_application_iff`, `art4_equal_application_negated_iff`, `art4_equal_application_edges` |
| 第4条第二款（不允许超越法律的特权） | 不享有超越法律的特权（“有超越法律的特权”之否定） → 第4条第二款要求成立；享有特权的违反本款。 | `art4_no_privilege_beyond_law_iff`, `art4_no_privilege_beyond_law_negated_iff`, `art4_no_privilege_beyond_law_edges` |

**未纳入本模块。** “对任何人犯罪”“适用法律上一律平等”“超越法律的特权”的认定，第3条、第5条与具体罪名的构成要件，均由外部规范或事实核定。

**适用说明。** 第4条第一款为单条件适用对象；第二款以否定式刻画“不允许任何人有超越法律的特权”。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EqualityBeforeLawCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.EqualityBeforeLawCrime.lean --check-downstream`（生成 4 个候选：4 有效、0 无效；拦截 4/4，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第004条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-equality-before-law.json`](../../../data/semantic_coverage/criminal-equality-before-law.json)。
