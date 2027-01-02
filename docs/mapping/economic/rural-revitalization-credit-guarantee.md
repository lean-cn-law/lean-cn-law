## 《乡村振兴促进法》第六十三条：财政金融政策与农业信贷担保

《中华人民共和国乡村振兴促进法》（cn_05_060，2021-04-29 通过，2021-06-01 施行）第六十三条分两款：第1款规定国家综合运用财政、金融等政策措施，完善政府性融资担保机制，依法完善乡村资产抵押担保权能，改进、加强乡村振兴的金融支持和服务；第2款规定财政出资设立的农业信贷担保机构应主要为从事农业生产和与农业生产直接相关的经营主体服务。

模块 `CnLaw.Semantics.Economic.RuralRevitalization.CreditGuarantee`，命名空间 `CnLaw.Semantics.Economic.RuralRevitalization.CreditGuarantee`。与既有 `RuralRevitalization` 各模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第63条第1款 | 综合运用政策措施 ∧ 完善政府性融资担保机制 ∧ 依法完善乡村资产抵押担保权能 ∧ 改进金融支持和服务 ∧ 加强金融支持和服务 全部成立 → 第1款要求成立。 | `art63_paragraph1_iff`, `art63_paragraph1_negated_iff`, `art63_paragraph1_edges` |
| 第63条第2款 | 主要服务从事农业生产主体 ∧ 主要服务与农业生产直接相关主体 → 第2款要求成立。 | `art63_paragraph2_iff`, `art63_paragraph2_negated_iff`, `art63_paragraph2_edges` |

**未纳入本模块。** 各项任务落实及“财政、金融等政策措施”“政府性融资担保机制”“主要”“与农业生产直接相关”的认定，均由外部事实或有权解释核定；“等政策措施”为不穷尽列举。

**适用说明。** 模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；未定只在可能影响结果时传播、不塌陷为否定。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Economic.RuralRevitalization.CreditGuarantee`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/RuralRevitalization/CreditGuarantee.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_05_060/articles/第063条.md`；全国覆盖登记见 [`data/semantic_coverage/rural-revitalization-credit-guarantee.json`](../../../data/semantic_coverage/rural-revitalization-credit-guarantee.json)。
