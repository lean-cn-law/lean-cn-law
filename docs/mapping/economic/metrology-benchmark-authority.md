## 《计量法》第五条：国务院计量行政部门建立计量基准器具

《中华人民共和国计量法》（cn_05_005，2018-10-26 第五次修正施行）第五条：国务院计量行政部门负责建立各种计量基准器具，作为统一全国量值的最高依据。

模块 `CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority`，命名空间 `CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority`。与既有 `Metrology` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第5条（基准器具） | 国务院计量行政部门 ∧ 建立各种计量基准器具 ∧ 作为统一全国量值最高依据 → 第5条要求成立。 | `art5_benchmark_instruments_authority_iff`, `art5_benchmark_instruments_authority_negated_iff`, `art5_benchmark_instruments_authority_edges` |

**未纳入本模块。** 职责主体、基准器具建立与最高依据地位的具体认定，均由外部规范或事实核定。

**适用说明。** 第5条为三要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority.lean --check-downstream`（生成 10 个候选：10 有效、0 无效；拦截 10/10，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_005/articles/第005条.md`；全国覆盖登记见 [`data/semantic_coverage/metrology-benchmark-authority.json`](../../../data/semantic_coverage/metrology-benchmark-authority.json)。
