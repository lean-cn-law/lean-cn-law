## 《社区矫正法》第五十八条：在矫正期间年满十八周岁继续按未成年人规定执行

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：未成年社区矫正对象在社区矫正期间年满十八周岁的，继续按照未成年人社区矫正有关规定执行。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation`，命名空间 `CnLaw.Semantics.CommunityCorrections.AgeEighteenContinuation`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第58条（继续适用未成年人规定） | 在社区矫正期间年满十八周岁 ∧ 继续按照未成年人社区矫正有关规定执行 → 第58条要求成立。 | `art58_continuation_iff`, `art58_continuation_negated_iff`, `art58_continuation_edges` |
| 第58条（年龄阈值，Nat 模型） | 年龄满 18 周岁成立；不满 18 周岁否定（边界 17/18）。 | `art58_eighteen_age_threshold_iff`, `art58_eighteen_age_threshold_negated_iff`, `art58_eighteen_age_threshold_edges` |

**未纳入本模块。** “在社区矫正期间年满十八周岁”的周岁计算与“未成年人社区矫正有关规定”的具体条款，均由外部规范或事实核定；“年满十八周岁”由 Nat 年龄阈值模型核验（边界 17/18）。

**适用说明。** 第58条为二要件合取，另有 Nat 年龄阈值模型。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation.lean --check-downstream`（生成 11 个候选：11 有效、0 无效；拦截 11/11，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第058条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-age-eighteen-continuation.json`](../../../data/semantic_coverage/community-corrections-age-eighteen-continuation.json)。
