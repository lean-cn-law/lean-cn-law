## 《刑法》第八十五条：假释考验期满

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十五条：对假释的犯罪分子，在假释考验期限内，依法实行社区矫正，如果没有本法第八十六条规定的情形，假释考验期满，就认为原判刑罚已经执行完毕，并公开予以宣告。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ParoleCompletionCrime` · 命名空间 `CnLaw.Semantics.CriminalParoleCompletion`。与既有总则模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第85条（假释考验期满） | 假释考验期满 ∧ 没有本法第八十六条规定的情形 → 认为原判刑罚已经执行完毕。 | `art85_parole_completion_iff`, `art85_parole_completion_negated_iff`, `art85_parole_completion_edges` |

**未纳入本模块。** “假释考验期满”“本法第八十六条规定的情形”的认定，社区矫正的具体内容与执行、公开宣告程序，第86条撤销假释的情形（另有模块），均由外部规范或事实核定。

**适用说明。** 第85条假释考验期满的法律后果要件为“假释考验期满 ∧ 没有本法第八十六条规定的情形”（二要件合取）。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ParoleCompletionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ParoleCompletionCrime.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第085条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-parole-completion.json`](../../../data/semantic_coverage/criminal-parole-completion.json)。
